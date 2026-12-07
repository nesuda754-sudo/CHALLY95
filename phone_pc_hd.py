# -*- coding: utf-8 -*-
import asyncio
import ctypes
import io
import json
import math
import os
import re
import secrets
import shutil
import socket
import subprocess
import sys
import threading
import time
import traceback
from concurrent.futures import ThreadPoolExecutor
from importlib.util import find_spec

PORT = 8080
SECRET = secrets.token_urlsafe(24)
ssh_process = None
pending = None
occupied = False
video_ticket = None
frame_busy = False

PAGE = r"""<!doctype html>
<html lang="ru"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<title>Пульт ПК</title>
<style>
*{box-sizing:border-box} [hidden]{display:none!important}
body{margin:0;height:100vh;height:100dvh;background:#101316;color:#f5f7f8;
font:16px/1.35 system-ui,sans-serif;display:flex;flex-direction:column;
padding:env(safe-area-inset-top) env(safe-area-inset-right) env(safe-area-inset-bottom) env(safe-area-inset-left)}
header,footer,aside{padding:7px;background:#1a2024}
nav,.row{display:flex;gap:4px;flex-wrap:wrap}
button,input,select{font:inherit;border:1px solid #49545c;border-radius:8px;padding:8px;
background:#293138;color:inherit;min-height:40px}
button{cursor:pointer;flex:1;touch-action:manipulation}
button[aria-pressed=true],#connect{background:#a9edca;color:#122119}
#status{font-size:.86rem;color:#cbd6da;margin:5px 0;overflow-wrap:anywhere}
main{position:relative;display:flex;flex:1;min-height:0;flex-direction:column;
align-items:center;justify-content:center;overflow:hidden}
#pad,#screen{touch-action:none;user-select:none;-webkit-user-select:none}
#pad{background:#050505;width:min(94vw,60vh);aspect-ratio:1;max-height:100%;
border:1px solid #394044;border-radius:12px;display:grid;place-items:center;color:#aab2b8}
#screen{display:none;background:black;width:100%;height:100%;object-fit:contain}
main[data-mode=split] #screen,main[data-mode=split] #pad{display:grid;height:50%;width:100%;border-radius:0}
main[data-mode=screen] #screen,main[data-mode=window] #screen{display:block}
main[data-mode=screen] #pad{display:none}
main[data-mode=window] #screen{position:absolute;right:8px;top:8px;width:40%;height:32%;
border:1px solid #91ada0;border-radius:8px}
aside{max-height:42vh;overflow:auto}aside .row{margin-bottom:5px}
input{flex:1;min-width:0;background:#101316}button:focus-visible,input:focus-visible{outline:2px solid #a9edca}
</style>
<header><nav aria-label="Режим">
<button data-mode="pad">Тачпад</button><button data-mode="split">50/50</button>
<button data-mode="screen">Экран</button><button data-mode="window">Окно</button></nav>
<label id="qualityBox" hidden>Качество <select id="quality">
<option value="1080p" selected>1080p · Full HD</option>
<option value="1440p">2K · 1440p</option>
<option value="auto">Авто · экономия трафика</option></select></label>
<div id="status" role="status">Для начала нажмите «Подключиться».</div>
<button id="connect">Подключиться</button></header>
<main data-mode="pad"><canvas id="screen" aria-label="Основной экран ПК"></canvas>
<div id="pad">Тачпад</div></main>
<aside id="panel" hidden><form id="form" class="row"><input id="entry" aria-label="Текст для ПК"
placeholder="Текст для ПК" maxlength="4000" autocomplete="off"><button>Отправить</button></form>
<div id="keys" class="row"></div></aside>
<footer class="row"><button id="left">ЛКМ</button><button id="right">ПКМ</button>
<button id="up" aria-label="Прокрутить вверх">↑</button><button id="down" aria-label="Прокрутить вниз">↓</button>
<button id="keyboard" aria-expanded="false">Клавиатура</button></footer>
<script>
'use strict';
const $=s=>document.querySelector(s), main=$('main'), canvas=$('#screen'), statusEl=$('#status');
const token=location.hash.slice(1);
let ws=null, ready=false, lastTap=null, mode='pad';
let pingStart=null, clockOffset=null, bestRTT=Infinity, calibrated=0, pingTimer=0;
let rtt=null, lastReply=0, lastFrame=0, lastError='', errorUntil=0, pendingText=null;
let videoKey=null, videoRequest=null, videoTimer=0, width=640, fastFrames=0;
const quality=$('#quality');
try{
  const saved=localStorage.getItem('pcVideoQuality');
  if(['auto','1080p','1440p'].includes(saved))quality.value=saved;
}catch{}
quality.onchange=()=>{
  try{localStorage.setItem('pcVideoQuality',quality.value)}catch{}
  videoRequest?.abort();videoRequest=null;fastFrames=0;width=640;
  refreshVideo();
};
const background=document.createElement('canvas');
let cursor=null, painted=null, hasImage=false;
const say=t=>statusEl.textContent=t;
const now=()=>performance.now();

function report(){
  if(!ready)return;
  if(now()<errorUntil){say(lastError);return}
  const link=now()-lastReply>1500 ? 'Жду ответ ПК' :
    (rtt===null?'Проверка связи':'Связь '+Math.round(rtt)+' мс');
  const video=lastFrame?canvas.width+'×'+canvas.height+' · кадр '+((now()-lastFrame)/1000).toFixed(1)+' с назад':'жду кадр';
  say(mode==='pad'?link:link+' · '+video);
}
function ping(){
  if(!ready || ws?.readyState!==1) return;
  if(pingStart===null){
    pingStart=now();ws.send(JSON.stringify({op:'ping'}));
  }
  report();
}
function send(op,data={},created=now()){
  if(!ready || ws?.readyState!==1 || clockOffset===null || now()-created>350)return false;
  if(ws.bufferedAmount>4096)return false;
  // Apply the clock offset to THIS event. A delayed ping does not age new swipes.
  ws.send(JSON.stringify({op,...data,stamp:(created+clockOffset)/1000}));
  return true;
}
function paintCursor(){
  if(!hasImage || mode==='pad')return;
  const ctx=canvas.getContext('2d');
  if(painted){
    const [x,y,p]=painted;
    ctx.drawImage(background,x-p,y-p,2*p,2*p,x-p,y-p,2*p,2*p);
    painted=null;
  }
  if(!cursor)return;
  const [x,y,w,h]=cursor;
  if(x<0 || y<0 || x>=w || y>=h)return;
  const cx=Math.floor(x*canvas.width/w), cy=Math.floor(y*canvas.height/h);
  const scale=Math.max(1,Math.max(canvas.width,canvas.height)/960);
  ctx.beginPath();ctx.arc(cx,cy,5*scale,0,Math.PI*2);
  ctx.fillStyle='white';ctx.fill();ctx.strokeStyle='black';ctx.lineWidth=2*scale;ctx.stroke();
  painted=[cx,cy,Math.ceil(6*scale)+2];
}
async function requestFrame(){
  if(!ready || !videoKey || mode==='pad' || document.hidden || videoRequest) return;
  clearTimeout(videoTimer);
  const automatic=quality.value==='auto';
  const preset=automatic?String(width):quality.value;
  const started=now(), controller=new AbortController();
  videoRequest=controller;
  const timeout=setTimeout(()=>controller.abort(),5000);
  let retry=0;
  try {
    const response=await fetch('/frame',{
      method:'POST', headers:{'X-Video-Key':videoKey,'X-Live-Cursor':'1'}, body:preset,
      cache:'no-store', signal:controller.signal
    });
    if(!response.ok) throw Error('frame '+response.status);
    const blob=await response.blob();
    if(videoRequest===controller && !controller.signal.aborted){
      await draw(blob,controller);
      if(videoRequest===controller)lastFrame=started;
    }
    if(videoRequest!==controller || !automatic)return;
    if(now()-started>150 || rtt>250){width=Math.max(320,width-160);fastFrames=0}
    else if(now()-started<55 && ++fastFrames>=45){width=Math.min(960,width+160);fastFrames=0}
  } catch {
    if(automatic && videoRequest===controller){width=320;fastFrames=0}
    retry=180;
  } finally {
    clearTimeout(timeout);
    if(videoRequest===controller){
      videoRequest=null;
      videoTimer=setTimeout(requestFrame,Math.max(retry,1000/(rtt>250?6:18)-(now()-started),0));
    }
  }
}
function refreshVideo(){
  clearTimeout(videoTimer);
  if(mode==='pad' || document.hidden || !ready){
    videoRequest?.abort();videoRequest=null;
  } else requestFrame();
}
function choose(m){
  mode=main.dataset.mode=m; lastTap=null;
  $('#qualityBox').hidden=m==='pad';
  document.querySelectorAll('nav button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.mode===m));
  refreshVideo();
}
document.querySelectorAll('nav button').forEach(b=>b.onclick=()=>choose(b.dataset.mode));
document.addEventListener('visibilitychange',refreshVideo);
choose('pad');
async function draw(blob,controller){
  const url=URL.createObjectURL(blob);
  try{
    const img=new Image(); img.src=url; await img.decode();
    if(controller.signal.aborted || videoRequest!==controller)return;
    if(canvas.width!==img.width || canvas.height!==img.height){
      canvas.width=img.width; canvas.height=img.height;
    }
    if(background.width!==img.width || background.height!==img.height){
      background.width=img.width;background.height=img.height;
    }
    background.getContext('2d').drawImage(img,0,0);
    canvas.getContext('2d').drawImage(background,0,0);
    hasImage=true;painted=null;paintCursor();
  }finally{URL.revokeObjectURL(url)}
}
$('#connect').onclick=()=>{
  if(!token){say('Откройте полную ссылку с # из консоли ПК.');return}
  const sock=new WebSocket((location.protocol==='https:'?'wss://':'ws://')+location.host+'/ws');
  ws=sock; $('#connect').hidden=true; say('Соединение…');
  sock.onopen=()=>sock.send(JSON.stringify({token}));
  sock.onmessage=e=>{
    const m=JSON.parse(e.data);
    if(m.code) say('Введите на ПК код '+m.code+' и нажмите Enter. Код действует минуту.');
    if(m.ready){
      videoKey=m.video;ready=true;lastReply=now();say('Проверка связи…');
      ping();pingTimer=setInterval(ping,220);requestFrame();
    }
    if(typeof m.pong==='number' && pingStart!==null){
      const arrival=now();
      rtt=arrival-pingStart;
      if(rtt<=bestRTT || clockOffset===null || (arrival-calibrated>60000 && rtt<250)){
        clockOffset=m.pong*1000-(arrival+pingStart)/2;
        bestRTT=rtt;calibrated=arrival;
      }
      lastReply=arrival;pingStart=null;report();
    }
    if(m.cursor){
      cursor=m.cursor;paintCursor();
    }
    if(m.textAck && m.textAck===pendingText?.id){
      if(m.applied && $('#entry').value===pendingText.value)$('#entry').value='';
      pendingText=null;
    }
    if(m.info){lastError=m.info;errorUntil=now()+5000;report()}

  };
  sock.onerror=()=>say('Не удалось связаться с ПК.');
  sock.onclose=e=>{
    clearInterval(pingTimer);ready=false;videoKey=null;refreshVideo();
    clockOffset=null;bestRTT=Infinity;pingStart=null;rtt=null;ws=null;
    cursor=painted=lastTap=pendingText=null;hasImage=false;lastFrame=errorUntil=0;canvas.width=canvas.width;
    $('#connect').hidden=false;say(e.reason || 'Связь закрыта. Можно подключиться снова.');
  };
};
for(const [id,op,data] of [
  ['left','click',{button:'left'}],['right','click',{button:'right'}],
  ['up','scroll',{n:3}],['down','scroll',{n:-3}]]){
  $('#'+id).onclick=()=>send(op,data);
}
$('#keyboard').onclick=()=>{
  const panel=$('#panel');panel.hidden=!panel.hidden;
  $('#keyboard').setAttribute('aria-expanded',!panel.hidden);
  if(!panel.hidden) $('#entry').focus();
};
$('#form').onsubmit=e=>{
  e.preventDefault();const field=$('#entry');
  const id=String(now());
  if(!pendingText && field.value && send('text',{text:field.value,id}))pendingText={id,value:field.value};
};
for(const k of ['Enter','Backspace','Esc','Win','Alt+Tab','Ctrl+C','Ctrl+V','Громкость +','Громкость −','Mute','Play/Pause']){
  const b=document.createElement('button');b.textContent=k;b.onclick=()=>send('key',{key:k});$('#keys').append(b);
}
function gestures(el){
  let finger=null;
  el.onpointerdown=e=>{
    if(!ready || finger || !e.isPrimary || e.button!==0)return;
    finger={id:e.pointerId,x:e.clientX,y:e.clientY,startX:e.clientX,startY:e.clientY,
      moved:false,start:performance.now(),sample:e.timeStamp,dx:0,dy:0};
    el.setPointerCapture(e.pointerId);
  };
  function flush(f){
    if(f.dx || f.dy){send('move',{dx:f.dx,dy:f.dy},f.sample);f.dx=f.dy=0}
  }
  el.onpointermove=e=>{
    const f=finger;if(!f || f.id!==e.pointerId)return;
    if(e.timeStamp-f.sample>350){
      f.x=e.clientX;f.y=e.clientY;f.dx=f.dy=0;f.moved=true;
    }
    f.sample=e.timeStamp;
    if(Math.hypot(e.clientX-f.startX,e.clientY-f.startY)>4)f.moved=true;
    if(!f.moved)return;
    f.dx+=(e.clientX-f.x)*1.6;f.dy+=(e.clientY-f.y)*1.6;
    f.x=e.clientX;f.y=e.clientY;
    if(!f.raf)f.raf=requestAnimationFrame(()=>{f.raf=0;flush(f)});
  };
  el.onpointerup=e=>{
    const f=finger;if(!f || f.id!==e.pointerId)return;
    cancelAnimationFrame(f.raf);flush(f);finger=null;
    const now=performance.now();
    if(f.moved || now-f.start>300){lastTap=null;return}
    if(el!==canvas){send('click',{button:'left'});return}
    if(lastTap && now-lastTap.t<380 && Math.hypot(e.clientX-lastTap.x,e.clientY-lastTap.y)<28){
      send('click',{button:'left'});lastTap=null;
    }else lastTap={t:now,x:e.clientX,y:e.clientY};
  };
  el.onlostpointercapture=el.onpointercancel=()=>{
    if(finger)cancelAnimationFrame(finger.raf);finger=null;
  };
}
gestures($('#pad'));gestures(canvas);
</script></html>"""

KEYS = {k: (k.lower(),) for k in ("Enter", "Backspace", "Esc", "Win")}
KEYS.update({"Alt+Tab": ("alt","tab"), "Ctrl+C": ("ctrl","c"), "Ctrl+V": ("ctrl","v"),
             "Громкость +": ("volumeup",), "Громкость −": ("volumedown",),
             "Mute": ("volumemute",), "Play/Pause": ("playpause",)})

def install():
    packages = {"aiohttp":"aiohttp", "pyautogui":"PyAutoGUI", "pyperclip":"pyperclip",
                "mss":"mss", "PIL":"Pillow", "qrcode":"qrcode"}
    missing = [pkg for module, pkg in packages.items() if find_spec(module) is None]
    if missing:
        subprocess.run([sys.executable, "-m", "pip", "install", *missing], check=True)

def command(d):
    import pyautogui as pg
    import pyperclip
    op = d.get("op")
    if op == "move":
        def delta(name):
            n = d.get(name)
            if type(n) not in (int, float) or not math.isfinite(n):
                raise ValueError("Координата")
            return round(max(-2000, min(2000, n)))
        pg.moveRel(delta("dx"), delta("dy"))
    elif op == "click" and d.get("button") in ("left","right"):
        pg.click(button=d["button"])
    elif op == "scroll" and type(d.get("n")) is int:
        pg.scroll(max(-10, min(10, d["n"])))
    elif op == "key" and d.get("key") in KEYS:
        pg.hotkey(*KEYS[d["key"]])
    elif op == "text" and isinstance(d.get("text"), str) and 0 < len(d["text"]) <= 4000:
        pyperclip.copy(d["text"])
        pg.hotkey("ctrl","v")

# Values are landscape bounds, JPEG quality and chroma subsampling.
# 4:4:4 preserves coloured text edges in the two high-resolution modes.
FRAME_PRESETS = {
    "1080p": (1920, 1080, 84, 0),
    "1440p": (2560, 1440, 84, 0),
    **{str(n): (n, n, 36, 2) for n in (320, 480, 640, 800, 960)},
}

class Capture:
    def __init__(self):
        self.grabber = None

    def frame(self, preset, with_cursor=True):
        import mss
        import pyautogui as pg
        from PIL import Image, ImageDraw
        if self.grabber is None:
            self.grabber = mss.mss()
        w, h = pg.size()
        shot = self.grabber.grab({"left":0, "top":0, "width":w, "height":h})
        img = Image.frombytes("RGB", (w,h), shot.bgra, "raw", "BGRX")
        max_w, max_h, quality, subsampling = FRAME_PRESETS[preset]
        bounds = (max_w, max_h) if w >= h else (max_h, max_w)
        if w > bounds[0] or h > bounds[1]:
            img.thumbnail(bounds, Image.Resampling.LANCZOS if quality > 36 else Image.Resampling.BILINEAR)
        x, y = pg.position()
        if with_cursor and 0 <= x < w and 0 <= y < h:
            x, y = int(x*img.width/w), int(y*img.height/h)
            draw = ImageDraw.Draw(img)
            draw.ellipse((x-5,y-5,x+5,y+5), fill="white", outline="black", width=2)
        out = io.BytesIO()
        img.save(out, "JPEG", quality=quality, subsampling=subsampling)
        return out.getvalue()

    def close(self):
        if self.grabber:
            self.grabber.close()

def confirm(code):
    if pending and secrets.compare_digest(pending[0], code) and not pending[1].done():
        pending[1].set_result(True)

def console(loop):
    for line in sys.stdin:
        code = line.strip()
        if code == "66":
            try:
                if ssh_process and ssh_process.poll() is None:
                    ssh_process.kill()
            finally:
                os._exit(0)
        if code.isascii() and code.isdigit():
            loop.call_soon_threadsafe(confirm, code)

def current_pointer():
    import pyautogui as pg
    x, y = pg.position()
    w, h = pg.size()
    return [x, y, w, h]


def fresh(data):
    stamp = data.get("stamp")
    return type(stamp) in (int, float) and -0.5 <= time.monotonic() - stamp <= 0.9


def live_command(data):
    if not fresh(data):
        return False
    command(data)
    return True


async def frame(request):
    from aiohttp import web
    global frame_busy
    ticket = request.headers.get("X-Video-Key", "")
    if not video_ticket or not ticket.isascii() or not secrets.compare_digest(ticket, video_ticket):
        raise web.HTTPForbidden()
    preset = await request.text()
    if preset not in FRAME_PRESETS:
        raise web.HTTPBadRequest()
    if frame_busy:
        raise web.HTTPTooManyRequests()
    frame_busy = True
    try:
        loop = asyncio.get_running_loop()
        data = await loop.run_in_executor(request.app["pool"], request.app["capture"].frame, preset,
                                          request.headers.get("X-Live-Cursor") != "1")
        if ticket != video_ticket:
            raise web.HTTPForbidden()
        return web.Response(body=data, content_type="image/jpeg", headers={"Cache-Control":"no-store"})
    finally:
        frame_busy = False


async def websocket(request):
    from aiohttp import web, WSMsgType
    global occupied, pending, video_ticket
    ws = web.WebSocketResponse(heartbeat=25, max_msg_size=32768, compress=False)
    await ws.prepare(request)
    owns = False
    loop = asyncio.get_running_loop()
    try:
        hello = await ws.receive_json(timeout=8)
        token = hello.get("token") if isinstance(hello,dict) else None
        if not isinstance(token,str) or not token.isascii() or not secrets.compare_digest(token, SECRET):
            await ws.close(code=1008, message="Откройте QR-код из консоли.".encode())
            return ws
        if occupied:
            await ws.close(code=1008, message="Уже есть подключение или запрос.".encode())
            return ws
        owns = occupied = True
        code = f"{secrets.randbelow(1000000):06d}"
        approval = loop.create_future()
        pending = (code, approval)
        print("Запрос управления. Для разрешения введите код с вашего телефона.", flush=True)
        await ws.send_json({"code":code})
        await asyncio.wait_for(approval, 60)
        pending = None
        video_ticket = secrets.token_urlsafe(24)
        await ws.send_json({"ready":True, "video":video_ticket})
        print("Телефон подключён. Для выхода введите 66.", flush=True)
        last_cursor = 0.0
        async for msg in ws:
            if msg.type != WSMsgType.TEXT:
                break
            d = json.loads(msg.data)
            if not isinstance(d, dict):
                break
            if d.get("op") == "ping":
                cursor = await asyncio.to_thread(current_pointer)
                await ws.send_json({"pong": time.monotonic(), "cursor": cursor})
                continue
            op = d.get("op")
            try:
                # Reject packets from a stalled connection before scheduling OS input.
                applied = fresh(d) and await asyncio.to_thread(live_command, d)
                if op == "text":
                    await ws.send_json({"textAck": d.get("id"), "applied": applied})
                if applied and op == "move" and time.monotonic()-last_cursor >= 1/30:
                    cursor = await asyncio.to_thread(current_pointer)
                    await ws.send_json({"cursor": cursor})
                    last_cursor = time.monotonic()
            except Exception as exc:
                import pyautogui as pg
                message = ("Курсор в углу. Сдвиньте его мышью на ПК."
                           if isinstance(exc, pg.FailSafeException) else "Ошибка ввода: "+str(exc))
                await ws.send_json({"info": message, "textAck": d.get("id"), "applied": False})
    except asyncio.TimeoutError:
        await ws.close(code=1008, message="Время подключения истекло.".encode())
    except (ValueError,TypeError,ConnectionError):
        pass
    finally:
        if owns:
            video_ticket = None
            pending = None
            occupied = False
            print("Сеанс закрыт.", flush=True)
        await ws.close()
    return ws

def show_link(label, base):
    import qrcode
    url = base.rstrip("/") + "/#" + SECRET
    print(f"\n{label}\n{url}", flush=True)
    qr = qrcode.QRCode(border=4)
    qr.add_data(url)
    qr.make()
    qr.print_ascii(invert=True)
    sys.stdout.flush()

def local_ips():
    found = []
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sock:
        try:
            sock.connect(("192.0.2.1",9))
            found.append(sock.getsockname()[0])
        except OSError:
            pass
    try:
        found.extend(socket.gethostbyname_ex(socket.gethostname())[2])
    except OSError:
        pass
    return list(dict.fromkeys(ip for ip in found if not ip.startswith("127.")))

def firewall():
    name = "PhonePC TCP 8080 Private LAN"
    base = ["netsh", "advfirewall", "firewall"]
    if subprocess.run([*base,"show","rule","name="+name], capture_output=True).returncode == 0:
        return
    args = ["advfirewall","firewall","add","rule","name="+name,"dir=in","action=allow",
            "protocol=TCP","localport=8080","profile=private","remoteip=LocalSubnet",
            "program="+sys.executable]
    # Elevate only netsh. The remote desktop server keeps normal user privileges.
    line = subprocess.list2cmdline(args).replace("'", "''")
    ps = f"try {{ exit (Start-Process netsh.exe -ArgumentList '{line}' -Verb RunAs -Wait -PassThru).ExitCode }} catch {{ exit 1 }}"
    if subprocess.run(["powershell.exe","-NoProfile","-Command",ps]).returncode:
        print("Правило не добавлено. Можно подключиться через туннель или USB.", flush=True)

def tunnel():
    global ssh_process
    ssh = shutil.which("ssh")
    if not ssh:
        print("Для туннеля установите компонент Windows «Клиент OpenSSH».", flush=True)
        return
    args = [ssh,"-T","-o","StrictHostKeyChecking=accept-new","-o","BatchMode=yes",
            "-o","ExitOnForwardFailure=yes","-o","ServerAliveInterval=20",
            "-o","ConnectTimeout=12","-R","80:127.0.0.1:8080","nokey@localhost.run"]
    with subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace") as proc:
        ssh_process = proc
        for line in proc.stdout:
            line = re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", line)
            for url in re.findall(r"https://[\w.-]+", line):
                if ("tunneled" in line.lower() or "forwarding" in line.lower()
                        or re.fullmatch(r"https://[a-z0-9-]+\.lhr\.life", url)):
                    show_link("Через интернет", url)
                    break
            if any(s in line.lower() for s in ("denied","failed","timed out","refused","host identification")):
                print("SSH:", line.strip(), flush=True)
    print("Туннель закрыт. Локальное подключение доступно.", flush=True)

async def main():
    from aiohttp import web
    usb = "--usb" in sys.argv
    app = web.Application()
    capture = Capture()
    async def index(request):
        return web.Response(text=PAGE, content_type="text/html", headers={
            "Cache-Control":"no-store", "Referrer-Policy":"no-referrer", "X-Frame-Options":"DENY"})
    app.router.add_get("/",index)
    app.router.add_get("/ws",websocket)
    app.router.add_post("/frame",frame)
    loop = asyncio.get_running_loop()
    with ThreadPoolExecutor(max_workers=1) as pool:
        app["pool"], app["capture"] = pool, capture
        runner = web.AppRunner(app, access_log=None)
        await runner.setup()
        try:
            await web.TCPSite(runner,"127.0.0.1" if usb else "0.0.0.0",PORT).start()
            print("Для немедленного выхода введите 66 и нажмите Enter.", flush=True)
            threading.Thread(target=console,args=(loop,),daemon=True).start()
            if usb:
                subprocess.run(["adb","reverse","tcp:8080","tcp:8080"], check=True)
                show_link("Android по USB", "http://127.0.0.1:8080")
            else:
                for ip in local_ips():
                    show_link("В одной сети Wi-Fi", f"http://{ip}:{PORT}")
                try:
                    await asyncio.to_thread(firewall)
                except OSError as exc:
                    print("Не удалось настроить брандмауэр:", exc, flush=True)
                def start_tunnel():
                    try:
                        tunnel()
                    except Exception as exc:
                        print("Туннель:", exc, flush=True)
                threading.Thread(target=start_tunnel,daemon=True).start()
            await asyncio.Future()
        finally:
            if ssh_process and ssh_process.poll() is None:
                ssh_process.kill()
            await runner.cleanup()
            await loop.run_in_executor(pool,capture.close)

if __name__ == "__main__":
    try:
        if os.name != "nt":
            raise RuntimeError("Запустите скрипт на компьютере с Windows.")
        if sys.version_info < (3,10):
            raise RuntimeError("Требуется Python 3.10 или новее.")
        try:
            ctypes.windll.shcore.SetProcessDpiAwareness(2)
        except (AttributeError,OSError):
            ctypes.windll.user32.SetProcessDPIAware()
        install()
        import pyautogui
        pyautogui.PAUSE = 0
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
    except Exception:
        traceback.print_exc()
        input("Нажми Enter...")
