(() => {
  'use strict';
  const byId = id => document.getElementById(id);
  const gold = '#ffd178', blue = '#99c5ff', mint = '#76e4c9', ivory = '#fff6e4';
  const numeral = n => String(n).replace('-', '−');
  const position = n => n === 0 ? 'at zero' :
    Math.abs(n) + (Math.abs(n) === 1 ? ' step ' : ' steps ') + (n > 0 ? 'right' : 'left');
  const label = n => n < 0 ? '(' + numeral(n) + ')' : numeral(n);
  let sign = 1;

  // x and y are fixed physical positions, measured rightward from the mark.
  // Convert to the chosen numbering, operate, then map back to the chain.
  function answers(x, y, direction) {
    const a = direction*x, b = direction*y;
    return {a, b, sum: a+b, product: a*b,
      sumPosition: direction*(a+b), productPosition: direction*(a*b)};
  }

  function diagram(id, x, y, ans) {
    const el = byId(id), upper = id === 'top';
    const width = el.clientWidth, height = el.clientHeight;
    if (!width || !height) return;
    const tiny = width < 520;
    const size = tiny ? 13 : 16;
    const range = 9;
    const pitch = (width-12)/(2*range+2);
    const r = Math.min(pitch*.32, 14);
    const center = width/2, line = height*(upper ? .44 : .47);
    const X = i => center+i*pitch;
    const target = upper ? ans.sumPosition : ans.productPosition;
    const axis = X((x+y)/2);
    const name = upper ? 'Sum' : 'Product';
    const tag = Math.max(upper ? 25 : 38, Math.min(width-(upper ? 25 : 38), X(target)));
    const ascender = line-r-17, baseline = height-9;
    let html = '';
    function stroke(x1, y1, x2, y2, color, w=1.7, dashed=false) {
      html += '<line x1="'+x1+'" x2="'+x2+'" y1="'+y1+'" y2="'+y2+'" stroke="'+color+
        '" stroke-width="'+w+'"'+(dashed ? ' stroke-dasharray="4 5"' : '')+'/>';
    }
    function text(t, px, py, color, scale=1) {
      html += '<text x="'+px+'" y="'+py+'" text-anchor="middle" font-weight="600" font-size="'+
        size*scale+'" fill="'+color+'">'+t+'</text>';
    }
    function circle(px, py, radius, fill, border, w=1.6) {
      html += '<circle cx="'+px+'" cy="'+py+'" r="'+radius+'" fill="'+fill+
        '" stroke="'+border+'" stroke-width="'+w+'"/>';
    }
    stroke(4,line,width-4,line,'#a78a59',2.7);
    for (const edge of [4,width-4]) {
      const inward = edge < center ? 6 : -6;
      for (const dy of [5,-5]) stroke(edge,line,edge+inward,line+dy,'#a78a59');
    }
    if (upper) {
      if (x !== y) stroke(axis,5,axis,ascender-size-3,'#d4deeb',1.3,true);
      stroke(axis,ascender+5,axis,height-28,'#d4deeb',1.3,true);
      if (x !== y) {
        html += '<path d="M '+X(x)+' '+(ascender-6)+' Q '+axis+' '+(-ascender+11)+' '+X(y)+' '+
          (ascender-6)+'" fill="none" stroke="#c3d1e3" stroke-width="1.5"/>';
      }
      if (target !== 0) {
        const from = line+r+10;
        html += '<path d="M '+center+' '+(from+size+7)+' Q '+axis+' '+(2*(height-35)-from-size*.5-3.5)+' '+X(target)+' '+from+
          '" fill="none" stroke="'+mint+'" stroke-width="2"/>';
      }
    }
    for (let i=-range;i<=range;i++) {
      const here = upper && (i===x || i===y);
      const ink = here ? (x===y ? ivory : i===x ? gold : blue) : i===0 ? ivory :
        (!upper && i===sign ? gold : '#657996');
      circle(X(i),line,r,ink,'#091427');
      if (i===0) circle(center,line,.7*r,'#0e1829',ivory,1);
      if (i===target) circle(X(i),line,r+Math.min(5,pitch*.155),'none',mint,tiny ? 2 : 3);
    }
    if (upper) {
      if (x === y) text('A & B',X(x),ascender,ivory);
      else {
        text('A',X(x),ascender,gold);
        text('B',X(y),ascender,blue);
      }
    } else {
      text('1',X(sign),ascender,gold);
    }
    if (target !== 0) {
      text('0',center,line+r+22,ivory);
      stroke(X(target),line+r+8,tag,baseline-size-4,mint,1.5);
      text(name,tag,baseline,mint);
    } else {
      stroke(center,line+r+8,center,baseline-size-4,mint,1.5);
      text(name+' at 0',center,baseline,mint);
    }
    el.setAttribute('viewBox','0 0 '+width+' '+height);
    el.setAttribute('aria-label',upper ?
      'A '+position(x)+', B '+position(y)+'. The sum lands '+position(target)+'.' :
      'One is on the '+(sign>0?'right':'left')+'. The product lands '+position(target)+'.');
    el.innerHTML = html;
  }
  function render() {
    const x = Number(byId('a').value), y = Number(byId('b').value);
    const v = answers(x,y,sign);
    byId('left').setAttribute('aria-pressed',String(sign<0));
    byId('right').setAttribute('aria-pressed',String(sign>0));
    for (const [key,i] of [['a',x],['b',y]]) {
      byId('pos'+key.toUpperCase()).textContent = position(i);
      byId(key).setAttribute('aria-valuetext',position(i));
    }
    const add = numeral(v.a)+' + '+label(v.b)+' = '+numeral(v.sum);
    const mul = numeral(v.a)+' × '+label(v.b)+' = '+numeral(v.product);
    byId('sum').textContent = add;
    byId('product').textContent = mul;
    const fold = x===y ? 'Fold through A and B.' : 'The dotted fold swaps A and B.';
    const explain = fold+' Zero '+(v.sumPosition===0 ? 'stays put.' : 'lands '+position(v.sumPosition)+'.');
    const compare = v.productPosition===0 ? 'One input is zero, so the product stays at zero in both directions.' :
      'The product is '+position(v.productPosition)+'. Switch the direction and it lands '+position(-v.productPosition)+'.';
    byId('explain').textContent = explain;
    byId('compare').textContent = compare;
    byId('announce').textContent = add+'. '+explain+' '+mul+'. '+compare;
    diagram('top',x,y,v);
    diagram('bottom',x,y,v);
  }
  byId('left').onclick = () => { sign=-1; render(); };
  byId('right').onclick = () => { sign=1; render(); };
  byId('reset').onclick = () => { sign=1; byId('a').value='2'; byId('b').value='3'; render(); };
  for (const key of ['a','b']) byId(key).addEventListener('input',render);
  window.addEventListener('resize',render);
  byId('lab').hidden=false;
  render();
})();
