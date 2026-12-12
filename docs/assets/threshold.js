'use strict';

// All arithmetic in the theorem, including interval endpoints, uses BigInt.
function isqrt(n) {
  if (n < 0n) throw new RangeError('Negative radicand');
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const next = (x + n / x) / 2n;
    if (next >= x) return x;
    x = next;
  }
}

function solve(k, m) {
  if (typeof k !== 'bigint' || typeof m !== 'bigint' || k < m || m < 3n)
    throw new RangeError('k ≥ m ≥ 3');
  const max = (a, b) => a > b ? a : b;
  const choose2 = n => n * (n - 1n) / 2n;
  const H = choose2(m);
  const U = t => H + k * (t + 1n);
  const F = t => k - m + choose2(t + 1n) + (m - t) * U(t) + choose2(m - t);
  const G = k * k + (H + 1n) * k + m * (m - 2n);
  const x = m - 3n;
  const correction = 126n * (m + 2n) / (m + 17n);
  const K = m < 5n ? m : max(m + 1n, 1n + (x + isqrt(2n * x * x + correction)) / 2n);
  const patterns = [];
  let N = G;

  // Each triple gives an inclusive interval and its colour (red = 0, blue = 1).
  function standard() {
    const start = U(0n), end = k * start + H - 1n;
    patterns.push([[1n, start - 1n, 0], [start, end, 1], [end + 1n, N - 1n, 0]]);
  }
  function shifted(t) {
    const cut = U(t), top = F(t);
    const blocks = [[1n, t, 1], [t + 1n, cut - 1n, 0], [cut, top - 1n, 1]];
    if (top < N) blocks.push([top, N - 1n, 0]);
    patterns.push(blocks);
  }

  if (k > m) {
    // Round the quadratic vertex upwards at a tie, then test both neighbours.
    const v = max(1n, ((m - 1n) * (2n * k - m - 2n) + 2n * (k - 1n)) / (4n * (k - 1n)));
    N = max(G, F(v));
    if (N === G) standard();
    for (const t of [v - 1n, v]) if (t >= 1n && F(t) === N) shifted(t);
  } else if (k <= 4n) {
    standard();
    if (k === 4n) {
      patterns.push([[1n,1n,0], [2n,2n,1], [3n,12n,0], [13n,43n,1], [44n,51n,0]]);
      patterns.push([[1n,1n,0], [2n,12n,1], [13n,42n,0], [43n,51n,1]]);
    }
  } else {
    N = 1n + (k - 1n) * (k * (k + 5n) + max(0n, (k - 10n) ** 2n / 8n - 10n)) / 2n;
    if (k <= 19n) shifted(1n);
    if (k >= 19n)
      for (let t = (k - 1n) / 4n; t <= k / 4n; ++t) shifted(t);
  }
  return {N, K, G, patterns};
}

if (typeof module !== 'undefined') module.exports = {isqrt, solve};

function mount() {
  const $ = id => document.getElementById(id);
  const tr = document.documentElement.lang === 'tr';
  const local = (en, turkish) => tr ? turkish : en;
  const fields = [$('terms'), $('distinct')];
  const choices = [...document.querySelectorAll('[data-pair]')];
  function node(name, cls, label) {
    const el = document.createElement(name);
    el.className = cls;
    if (label !== undefined) el.textContent = label;
    return el;
  }
  function diagram(blocks, idx) {
    const wrap = node('div', 'variant');
    const bar = node('div', 'bar');
    bar.setAttribute('aria-hidden','true');
    const desc = node('div', 'ranges');
    const total = blocks[blocks.length - 1][1];
    for (const [a, b, blue] of blocks) {
      const cls = blue ? 'blue' : 'red';
      const stripe = node('span', cls);
      // Round only the visual lengths. Even a one-point interval remains visible.
      stripe.style.flexGrow = String((b - a + 1n) * 1000000n / total);
      bar.append(stripe);
      const item = node('span', 'range ' + cls);
      const name = blue ? local('Blue', 'Mavi') : local('Red', 'Kırmızı');
      item.append(node('b', '', name), document.createTextNode(a === b ? String(a) : a + '–' + b));
      desc.append(item);
    }
    const row = node('div', 'diagram');
    row.append(node('span', 'badge', String.fromCharCode(65 + idx)), bar);
    wrap.append(row, desc);
    return wrap;
  }

  function update() {
    const entries = fields.map(el => el.value.trim());
    const valid = entries.every(v => /^[0-9]{1,100}$/.test(v));
    const [k,m] = valid ? entries.map(BigInt) : [0n,0n];
    const okay = k >= m && m >= 3n;
    choices.forEach(el => el.setAttribute('aria-pressed', String(okay && el.dataset.pair === k + ',' + m)));
    $('answer').hidden = !okay;
    $('error').hidden = okay;
    fields.forEach(el => el.setAttribute('aria-invalid',String(!okay)));
    if (!okay) return;
    const {N,K,G,patterns} = solve(k,m);
    $('answer').classList.toggle('long', String(N).length > 7);
    $('threshold').textContent = String(N);
    $('onset').textContent = String(K);
    $('base').textContent = String(G);
    $('status').textContent = (N === G)
      ? local('The polynomial is exact for this pair.', 'Polinom bu çift için tam değeri verir.')
      : local('The threshold exceeds G by ' + (N - G) + '.', 'Eşik ile G arasındaki fark ' + (N - G) + '.');
    $('length').textContent = String(N - 1n);
    $('variants').replaceChildren(...patterns.map(diagram));
  }
  for (const field of fields) field.addEventListener('input', update);
  for (const btn of choices) btn.addEventListener('click', () => {
    const values = btn.dataset.pair.split(',');
    fields.forEach((field, i) => { field.value = values[i]; });
    update();
  });
  $('showPair').addEventListener('click', () => {
    fields[0].value = '92';
    fields[1].value = '79';
    update();
  });
  update();
  $('calculator').hidden = false;
  $('showPair').hidden = false;
}
if (typeof document !== 'undefined') mount();
