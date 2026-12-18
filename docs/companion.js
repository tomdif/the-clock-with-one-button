'use strict';
(() => {
  const get = id => document.getElementById(id);
  const dial = get('phase');
  for (let n=0;n<60;n++) {
    const tick = document.createElementNS('http://www.w3.org/2000/svg','path');
    tick.setAttribute('d','M200 42v'+(n%5===0?11:5));
    tick.setAttribute('stroke','var(--teal)');
    tick.setAttribute('transform','rotate('+6*n+' 200 196)');
    get('ticks').append(tick);
  }
  function draw(a) {
    const degrees=(a+360)%360;
    dial.value=degrees;
    const t=degrees*Math.PI/180, c=Math.cos(t), s=Math.sin(t);
    const x=200+154*c, y=196-154*s;
    get('arm-x').setAttribute('d','M200 196H'+x);
    get('arm-y').setAttribute('d','M'+x+' 196V'+y);
    get('arm').setAttribute('d','M200 196L'+x+' '+y);
    get('point').setAttribute('cx',x);
    get('point').setAttribute('cy',y);
    get('degrees').textContent=degrees+'°';
    get('dial').setAttribute('aria-label','Hand at '+degrees+' degrees counterclockwise from the right.');
    get('pz').textContent=((1+c)*100/32).toFixed(4)+'%';
    get('py').textContent=((1+s)*100/32).toFixed(4)+'%';
    get('phase-tip').textContent=degrees%180===0 ?
      'This hand points along the horizontal axis. Reversing the angle keeps the hand in place.' :
      'The first reading fits both '+degrees+'° and '+(360-degrees)+'°. The second places the hand '+(s>0?'above':'below')+' the horizontal axis.';
  }
  dial.addEventListener('input',()=>draw(dial.valueAsNumber));
  get('reverse').addEventListener('click',()=>draw(-dial.valueAsNumber));
  get('double').addEventListener('click',()=>draw(2*dial.valueAsNumber));
  get('quarter').addEventListener('click',()=>draw(90));
  draw(90);
})();

(() => {
  const root = document.getElementById("sphere-pair")
  const svg = root.querySelector(".fan")
  const controls = Array.from(root.querySelectorAll("[data-choice]"))
  const result = root.querySelector(".fit-result strong")
  const unit = Math.PI / 180
  const miss = Math.asin(4 / 69) / unit
  const rigid = 45 + miss / 2
  const target = 45 - miss / 2
  let choice = 0
  const format = x => Math.abs(x).toFixed(5) + "°"
  const el = (tag, at, value) => {
    const o = document.createElementNS("http://www.w3.org/2000/svg", tag)
    for (const [key, val] of Object.entries(at)) o.setAttribute(key, String(val))
    if (value !== undefined) o.textContent = value
    svg.appendChild(o)
  }
  function paint() {
    const W = Math.max(200, root.clientWidth)
    const r = Math.min(268, W * .465)
    const cx = W / 2, cy = r + 23, H = Math.ceil(cy + 14)
    svg.setAttribute("height", H)
    svg.setAttribute("viewBox", [0,0,W,H].join(" "))
    svg.replaceChildren()
    const small = W < 440
    const ink = "var(--foreground)", muted = "var(--muted-foreground)"
    const solid = "var(--rigid)", dashed = "var(--changed)"
    const pt = (theta, len) => [cx + len*Math.sin(theta*unit), cy - len*Math.cos(theta*unit)]
    const line = (a,b,color,sw,pattern) => el("line",{x1:a[0],y1:a[1],x2:b[0],y2:b[1],stroke:color,"stroke-width":sw,"stroke-dasharray":pattern||"none"})
    const arc = (a,b,len,col,sw) => {
      const start = pt(a,len), end = pt(b,len)
      el("path",{d:["M",start[0],start[1],"A",len,len,0,0,1,end[0],end[1]].join(" "),fill:"none",stroke:col,"stroke-width":sw})
    }
    for(let j=-63;j<=63;j++) {
      line(pt(j,r+4),pt(j,r+(j%5===0?13:8)),j%5===0?muted:"var(--border)",1)
    }
    arc(-63,63,r,muted,1.3)
    line([cx,cy],pt(0,r),muted,1,"2 5")
    const shift=choice*miss
    for(const sign of [-1,1]) {
      const fixed=sign*rigid+shift, moved=sign*target
      const a=pt(fixed,r), b=pt(moved,r)
      const equal=Math.abs(fixed-moved)<1e-7
      line([cx,cy],a,solid,equal?4:2.4)
      line([cx,cy],b,dashed,2.1,"6 4")
      const rad=small?4:5.5
      el("circle",{cx:a[0],cy:a[1],r:equal?rad+3:rad,fill:solid})
      const h=equal?rad*.74:rad*.9
      el("rect",{x:b[0]-h,y:b[1]-h,width:2*h,height:2*h,fill:dashed})
      const x = cx + sign * Math.min(W*.333,r*.78)
      const y = cy - r*.285
      el("text",{x,y,fill:muted,"font-size":small?12:13,"text-anchor":"middle"},sign<0?"Left miss":"Right miss")
      el("text",{x,y:y+22,fill:ink,"font-size":small?15:18,"font-weight":500,"text-anchor":"middle"},format(fixed-moved))
    }
    el("circle",{cx,cy,r:4.2,fill:ink})
    result.textContent = format(miss+Math.abs(shift))
    svg.setAttribute("aria-label","Left miss "+format(miss-shift)+", right miss "+format(miss+shift))
    controls.forEach(button=>button.setAttribute("aria-pressed",String(Number(button.dataset.choice)===choice)))
  }
  controls.forEach(button=>button.addEventListener("click",()=>{
    choice=Number(button.dataset.choice)
    paint()
  }))
  new ResizeObserver(paint).observe(root)
  paint()
})()
