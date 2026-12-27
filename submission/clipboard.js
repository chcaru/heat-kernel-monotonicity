const notice = document.getElementById('alert');
let timer;
function announce(message) {
 clearTimeout(timer);
 notice.textContent = message;
 timer = setTimeout(() => { notice.textContent = ''; }, 3000);
}
for (const btn of document.querySelectorAll('[data-copy]')) {
 btn.hidden = false;
 btn.addEventListener('click', async () => {
  const target = document.getElementById(btn.dataset.copy);
  try {
   await navigator.clipboard.writeText(target.textContent);
   announce(btn.dataset.label + ' copied');
  } catch {
   const range = document.createRange();
   range.selectNodeContents(target);
   const selection = window.getSelection();
   selection.removeAllRanges();
   selection.addRange(range);
   announce('Text selected. Press Ctrl+C or Command+C to copy.');
  }
 });
}
