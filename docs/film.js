(() => {
  'use strict';
  const get = id => document.getElementById(id);
  const film = get('movie');
  const poster = get('play');
  const chapters = Array.from(document.querySelectorAll('#chapters [data-seek]'));
  const share = get('share');
  const text = get('transcript');
  const pad = n => String(n).padStart(2,'0');
  const noMotion = matchMedia('(prefers-reduced-motion: reduce)');
  const stamp = t => pad(Math.floor(t/60))+':'+pad(Math.floor(t%60));
  let shareTimer;
  let pending = null;
  function activate() {
    poster.hidden = true;
    film.controls = true;
  }
  function highlight(time) {
    let current = 0;
    chapters.forEach((link, index) => {
      if (Number(link.dataset.seek) <= time + 0.001) current = index;
    });
    const active = chapters[current];
    const list = get('chapters');
    if (!active.hasAttribute('aria-current') && list.scrollHeight > list.clientHeight + 2) {
      const a=active.getBoundingClientRect(), b=list.getBoundingClientRect();
      if (a.top < b.top || a.bottom > b.bottom) list.scrollTop += (a.top+a.bottom-b.top-b.bottom)/2;
    }
    chapters.forEach((link, index) => {
      if (index === current) link.setAttribute('aria-current', 'true');
      else link.removeAttribute('aria-current');
    });
    get('position').textContent = pad(current+1)+' / '+pad(chapters.length);
    if (!shareTimer) share.querySelector('span').textContent =
      time < 1 ? 'Copy link' : 'Copy link at '+stamp(time);
  }
  function play() {
    activate();
    const result = film.play();
    if (result) result.catch(() => { if (film.error) get('error').hidden = false; });
  }
  function goTo(sec, autoPlay) {
    activate();
    if (film.readyState === 0) {
      pending = sec;
      if (film.networkState !== 2) film.load();
    } else {
      film.currentTime = Math.min(sec, film.duration);
    }
    highlight(sec);
    if (autoPlay) {
      play();
      const bounds = film.getBoundingClientRect();
      if (bounds.top < 0 || bounds.bottom > window.innerHeight) {
        film.scrollIntoView({block:'center', behavior:noMotion.matches ? 'instant':'smooth'});
      }
    }
  }
  function loadLocation() {
    const m = location.hash.match(/^#t=(\d+(?:\.\d+)?)$/);
    if (m) {
      const t=Number(m[1]), runtime=Number(film.dataset.duration);
      if (film.dataset.archive && t > runtime && t <= 1168.46) {
        location.replace(film.dataset.archive+location.hash);
        return;
      }
      goTo(Math.min(t,Number.isFinite(film.duration) ? film.duration : runtime),false);
    }
    if (location.hash === '#transcript') text.open = true;
  }
  film.addEventListener('loadedmetadata', () => {
    if (pending !== null) {
      film.currentTime = Math.min(pending, film.duration);
      pending = null;
    }
  });
  film.addEventListener('timeupdate', () => highlight(pending ?? film.currentTime));
  film.addEventListener('play', activate);
  film.addEventListener('error', () => { get('error').hidden = false; });
  film.querySelector('source').addEventListener('error', () => { get('error').hidden = false; });
  poster.addEventListener('click', () => {
    play();
    film.focus({preventScroll:true});
  });
  document.querySelectorAll('[data-seek]').forEach(link => {
    link.addEventListener('click', event => {
      if (event.ctrlKey || event.shiftKey || event.metaKey || event.altKey) return;
      event.preventDefault();
      goTo(Number(link.dataset.seek),true);
      history.replaceState(null,'','#t='+link.dataset.seek);
    });
  });
  get('open-text').addEventListener('click', () => { text.open = true; });
  share.addEventListener('click', async () => {
    const url = new URL(location.href);
    const time = pending ?? film.currentTime;
    url.hash = time < 1 ? '' : 't='+Number(time.toFixed(3));
    try {
      await navigator.clipboard.writeText(url.href);
      clearTimeout(shareTimer);
      share.querySelector('span').textContent = 'Link copied';
      shareTimer = setTimeout(() => {shareTimer=null; highlight(film.currentTime);},2200);
    } catch {
      window.prompt('Copy this film link',url.href);
    }
  });
  window.addEventListener('hashchange',loadLocation);
  film.controls = false;
  poster.hidden = false;
  share.hidden = false;
  highlight(0);
  loadLocation();
})();
