// The search box in the navbar: finds families, constants and contributors.
// Constants are listed only for searches with a number in them, such as
// "R(5,5)" or "kissing 8", since otherwise their family is the better result.
document.addEventListener('DOMContentLoaded', () => {
  const MAX_RESULTS = 20;
  const IGNORED_WORDS = ['in', 'of', 'for', 'the'];
  const input = document.getElementById('site-search');
  const menu = document.getElementById('site-search-results');
  const base = input.dataset.baseurl;

  // Lowercase, with accents removed and characters such as ℝ⁸ as r8
  const normalize = text => text.normalize('NFKD').replace(/\p{M}/gu, '').toLowerCase().replace(/ø/g, 'o');
  const words = text => normalize(text).match(/\p{L}+/gu) ?? [];
  const numbers = text => normalize(text).match(/\d+/g) ?? [];
  const compact = text => normalize(text).replace(/[^\p{L}\d]/gu, '');

  const makeEntry = (kind, name, url, keywords, description = []) => ({
    kind, name, url: base + url, keywords, description,
    nameWords: words(name), numbers: numbers(name), compact: compact(name),
  });

  // The index, fetched the first time it's needed
  let index = null;
  const loadIndex = () => index ??= fetch(`${base}/assets/generated/search.json`)
    .then(response => {
      if (!response.ok) throw new Error(response.status);
      return response.json();
    })
    .then(data => {
      const families = data.families.map(f =>
        makeEntry('Family', f.name, f.url, words(f.keywords), words(f.description)));
      const constants = data.constants.map(([id, name, family]) =>
        makeEntry('Constant', name, `/constants/${id}/`, families[family].keywords,
          [...families[family].nameWords, ...families[family].description]));
      const contributors = data.contributors.map(([slug, name, github]) =>
        makeEntry('Contributor', name, `/contributors/${slug}/`, words(github)));
      return [...families, ...constants, ...contributors];
    })
    .catch(error => { index = null; throw error; });  // Try again next time

  const parseQuery = text => {
    // Dimensions such as 3x3 are two numbers
    const query = normalize(text).replace(/(\d)\s*x\s*(?=\d)/g, '$1 ');
    return {words: words(query).filter(word => !IGNORED_WORDS.includes(word)), numbers: numbers(query), compact: compact(query), endsInNumber: /\d$/.test(query)};
  };

  // How well a word matches an entry, or 0 if it doesn't
  const scoreWord = (word, entry, hasNumbers) => {
    if (entry.nameWords.includes(word)) return 3;
    if (entry.keywords.includes(word)) return 2.5;
    // In R(5,5), R is notation, not the start of a word
    if (word.length === 1 && hasNumbers) return 0;
    if (entry.nameWords.some(w => w.startsWith(word)) || entry.keywords.some(w => w.startsWith(word))) return 2;
    if (word.length > 1 && entry.description.some(w => w.startsWith(word))) return 1;
    return 0;
  };

  // How well the numbers match an entry's, or 0 if they don't
  const scoreNumbers = (query, entry) => {
    const {numbers: wanted, endsInNumber} = query;
    const have = entry.numbers;
    if (wanted.length > have.length) return 0;
    const sameLength = wanted.length === have.length ? 1 : 0;
    if (wanted.every((n, i) => n === have[i])) return 5 + sameLength;
    // The last number may not be fully typed yet
    const last = wanted.length - 1;
    if (endsInNumber && wanted.every((n, i) => i === last ? have[i].startsWith(n) : n === have[i])) return 3 + sameLength;
    // In another order, as in R(6,4) for R(4,6)
    const left = [...have];
    for (const n of wanted) {
      const i = left.indexOf(n);
      if (i < 0) return 0;
      left.splice(i, 1);
    }
    return 1 + sameLength;
  };

  const score = (query, entry) => {
    let total = 0;
    if (query.numbers.length) {
      const numberScore = scoreNumbers(query, entry);
      if (!numberScore) return 0;
      total += 10 * numberScore;
    } else if (entry.kind === 'Constant') {
      return 0;
    }
    for (const word of query.words) {
      const wordScore = scoreWord(word, entry, query.numbers.length > 0);
      if (!wordScore) return 0;
      total += wordScore / query.words.length;
    }
    if (query.words.length && entry.nameWords[0]?.startsWith(query.words[0])) total += 0.5;
    if (entry.compact.includes(query.compact)) total += 0.5;
    return total;
  };

  let active = -1;
  const options = () => [...menu.querySelectorAll('.dropdown-item')];

  const setActive = i => {
    active = i;
    options().forEach((option, j) => {
      option.classList.toggle('active', j === i);
      option.setAttribute('aria-selected', j === i);
      if (j === i) option.scrollIntoView({block: 'nearest'});
    });
    if (i < 0) input.removeAttribute('aria-activedescendant');
    else input.setAttribute('aria-activedescendant', `site-search-result-${i}`);
  };

  const close = () => {
    menu.classList.remove('show');
    input.setAttribute('aria-expanded', 'false');
    setActive(-1);
  };

  const addMessage = text => {
    const message = document.createElement('div');
    message.className = 'dropdown-item-text text-muted small';
    message.textContent = text;
    menu.append(message);
  };

  const showResults = results => {
    menu.replaceChildren();
    results.slice(0, MAX_RESULTS).forEach((entry, i) => {
      const link = document.createElement('a');
      link.className = 'dropdown-item';
      link.id = `site-search-result-${i}`;
      link.href = entry.url;
      link.tabIndex = -1;
      link.setAttribute('role', 'option');
      const kind = document.createElement('span');
      kind.className = 'site-search-kind';
      kind.textContent = entry.kind;
      link.append(entry.name, kind);
      menu.append(link);
    });
    if (!results.length) addMessage('No families, constants or contributors found');
    if (results.length > MAX_RESULTS) addMessage(`and ${results.length - MAX_RESULTS} more`);
    menu.classList.add('show');
    menu.scrollTop = 0;
    input.setAttribute('aria-expanded', 'true');
    setActive(results.length ? 0 : -1);  // Enter opens the first result
  };

  const update = async () => {
    const text = input.value;
    const query = parseQuery(text);
    if (!query.compact) return close();
    let entries;
    try {
      entries = await loadIndex();
    } catch {
      menu.replaceChildren();
      addMessage("Search couldn't be loaded");
      menu.classList.add('show');
      return;
    }
    // Typed more, or left, before the index loaded
    if (input.value !== text || document.activeElement !== input) return;
    showResults(entries
      .map(entry => ({entry, score: score(query, entry)}))
      .filter(result => result.score > 0)
      .sort((a, b) => b.score - a.score)
      .map(result => result.entry));
  };

  input.addEventListener('focus', () => {
    loadIndex().catch(() => {});
    update();
  });
  input.addEventListener('input', update);
  input.addEventListener('blur', close);
  // Keep the focus, so that the menu is still there for the click
  menu.addEventListener('mousedown', event => event.preventDefault());

  input.addEventListener('keydown', event => {
    if (event.isComposing) return;
    const links = options();
    if (event.key === 'Escape') {
      close();
    } else if (event.key === 'Enter' && links[active]) {
      event.preventDefault();
      links[active].click();
    } else if ((event.key === 'ArrowDown' || event.key === 'ArrowUp') && links.length) {
      event.preventDefault();
      if (!menu.classList.contains('show')) return update();
      const step = event.key === 'ArrowDown' ? 1 : -1;
      setActive((active + step + links.length) % links.length);
    }
  });

  // Press / to search
  document.addEventListener('keydown', event => {
    if (event.key !== '/' || event.ctrlKey || event.metaKey || event.altKey) return;
    if (event.target.closest?.('input, textarea, select, [contenteditable]') || !input.offsetParent) return;
    event.preventDefault();
    input.focus();
  });
});
