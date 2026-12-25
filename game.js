'use strict';

/* КОНСТАНТИ */

const SIZE = 4;
const GOAL = [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0];
const MAX_NODES = 3000000; // ліміт вузлів IDA* — захист від зависання

/* УТІЛІТИ */

function shuffle(arr) {
  for (let i = arr.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [arr[i], arr[j]] = [arr[j], arr[i]];
  }
  return arr;
}

function isSolved(board) {
  for (let i = 0; i < 16; i++) {
    if (board[i] !== GOAL[i]) return false;
  }
  return true;
}

/*  ПЕРЕВІРКА РОЗВ'ЯЗНОСТІ */

/**
 * Для парної ширини (4) конфігурація розв'язна тоді й лише тоді,
 * коли (кількість інверсій + ряд порожньої клітинки від низу) — непарне.
 */
function countInversions(board) {
  let inv = 0;
  const tiles = board.filter(x => x !== 0);
  for (let i = 0; i < tiles.length; i++) {
    for (let j = i + 1; j < tiles.length; j++) {
      if (tiles[i] > tiles[j]) inv++;
    }
  }
  return inv;
}

function isSolvable(board) {
  const inv = countInversions(board);
  const blankIdx = board.indexOf(0);
  const blankRowFromBottom = SIZE - Math.floor(blankIdx / SIZE); // 1..4
  return (inv + blankRowFromBottom) % 2 === 1;
}

/* Оцінка ходів*/

function manhattan(board) {
  let sum = 0;
  for (let i = 0; i < 16; i++) {
    const val = board[i];
    if (val === 0) continue;
    const goalIdx = val - 1;
    const gr = Math.floor(goalIdx / SIZE);
    const gc = goalIdx % SIZE;
    const r = Math.floor(i / SIZE);
    const c = i % SIZE;
    sum += Math.abs(r - gr) + Math.abs(c - gc);
  }
  return sum;
}

/**
 * Лінійний конфлікт: два тайли в своєму цільовому ряду (стовпці),
 * але у зворотному порядку — кожна пара додає +2 до оцінки.
 */
function linearConflict(board) {
  let conflicts = 0;

  // Ряди
  for (let row = 0; row < SIZE; row++) {
    const tiles = [];
    for (let col = 0; col < SIZE; col++) {
      const val = board[row * SIZE + col];
      if (val !== 0 && Math.floor((val - 1) / SIZE) === row) {
        tiles.push(val);
      }
    }
    for (let i = 0; i < tiles.length; i++) {
      for (let j = i + 1; j < tiles.length; j++) {
        if (tiles[i] > tiles[j]) conflicts++;
      }
    }
  }

  // Стовпці
  for (let col = 0; col < SIZE; col++) {
    const tiles = [];
    for (let row = 0; row < SIZE; row++) {
      const val = board[row * SIZE + col];
      if (val !== 0 && (val - 1) % SIZE === col) {
        tiles.push(val);
      }
    }
    for (let i = 0; i < tiles.length; i++) {
      for (let j = i + 1; j < tiles.length; j++) {
        if (tiles[i] > tiles[j]) conflicts++;
      }
    }
  }

  return conflicts * 2;
}

function heuristic(board) {
  return manhattan(board) + linearConflict(board);
}

/* IDA* РОЗВ'ЯЗУВАЧ */

class IDASolver {
  constructor(board) {
    this.initial = board.slice();
    this.nodeCount = 0;
    this.timeout = false;
  }

  solve() {
    let bound = heuristic(this.initial);
    const path = [];

    while (true) {
      this.nodeCount = 0;
      const result = this.search(this.initial.slice(), 0, bound, -1, path);

      if (result === true) return path.slice();
      if (result === Infinity) return null; // таймаут

      bound = result;

      if (bound > 100) return null; // запобіжник
    }
  }

  search(board, g, bound, prevBlank, path) {
    this.nodeCount++;
    if (this.nodeCount > MAX_NODES) {
      this.timeout = true;
      return Infinity;
    }

    const h = heuristic(board);
    const f = g + h;
    if (f > bound) return f;
    if (h === 0) return true;

    const blankIdx = board.indexOf(0);
    const br = Math.floor(blankIdx / SIZE);
    const bc = blankIdx % SIZE;
    let min = Infinity;

    const directions = [];
    if (br > 0) directions.push(-SIZE);
    if (br < SIZE - 1) directions.push(SIZE);
    if (bc > 0) directions.push(-1);
    if (bc < SIZE - 1) directions.push(1);

    for (const dir of directions) {
      const nextBlank = blankIdx + dir;
      if (nextBlank === prevBlank) continue;

      // Робимо хід: порожня клітинка переміщується в nextBlank
      board[blankIdx] = board[nextBlank];
      board[nextBlank] = 0;
      path.push(nextBlank);

      const result = this.search(board, g + 1, bound, blankIdx, path);
      if (result === true) return true;
      if (result < min) min = result;

      // Скасовуємо хід
      path.pop();
      board[nextBlank] = board[blankIdx];
      board[blankIdx] = 0;
    }

    return min;
  }
}

/*СТАН ГРИ */

const state = {
  board: [],
  solution: null,
  solutionIndex: 0,
  playing: false,
  paused: false,
  solving: false,
  timerId: null,
  speed: 100,
  movesMade: 0,
  solveTime: 0,
  solvable: true,
  selectedTileIndex: null,
};

/* ГЕНЕРАЦІЯ */

function newBoard() {
  stopPlayback();

  let board;
  let attempts = 0;

  do {
    board = [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0];
    shuffle(board);
    attempts++;
  } while (!isSolvable(board) && attempts < 1000);

  // Якщо не вдалося — примусово робимо розв'язною
  if (!isSolvable(board)) {
    let i = 0, j = 1;
    while (board[i] === 0) i++;
    while (board[j] === 0 || j === i) j++;
    [board[i], board[j]] = [board[j], board[i]];
  }

  state.board = board;
  state.solution = null;
  state.solutionIndex = 0;
  state.playing = false;
  state.paused = false;
  state.solving = false;
  state.movesMade = 0;
  state.solvable = isSolvable(board);
  state.solveTime = 0;
  state.selectedTileIndex = null;

  render();
  updateUI();
}

/* РОЗВ'ЯЗАННЯ*/

function startSolving() {
  if (state.playing || state.solving) return;

  if (!isSolvable(state.board)) {
    setMessage('Ця позиція нерозв\'язна. Натисніть «Нова позиція».');
    return;
  }

  if (isSolved(state.board)) {
    setMessage('Головоломка вже зібрана!');
    return;
  }

  state.solving = true;
  setMessage('Бот думає...');
  updateUI();

  // Даємо браузеру перемалювати UI перед блокуванням
  setTimeout(() => {
    const t0 = performance.now();
    const solver = new IDASolver(state.board);
    const solution = solver.solve();
    const elapsed = performance.now() - t0;

    state.solveTime = elapsed;
    state.solving = false;

    if (!solution) {
      setMessage(`Бот не зміг знайти розв'язок за ${(elapsed / 1000).toFixed(1)} с. Спробуйте ще раз.`);
      updateUI();
      return;
    }

    state.solution = solution;
    state.solutionIndex = 0;
    state.playing = true;
    state.paused = false;

    setMessage(`Розв'язок знайдено за ${solution.length} ходів (${elapsed.toFixed(0)} мс). Виконую...`);
    updateUI();

    playNextMove();
  }, 50);
}

function playNextMove() {
  if (!state.playing || state.paused) return;
  if (!state.solution) return;

  if (state.solutionIndex >= state.solution.length) {
    state.playing = false;
    setMessage(`Головоломку зібрано! Ходів: ${state.movesMade}, час розв'язку: ${state.solveTime.toFixed(0)} мс.`);
    updateUI();
    return;
  }

  const blankIdx = state.board.indexOf(0);
  const nextBlank = state.solution[state.solutionIndex];

  // Переміщуємо: міняємо місцями 0 і сусідній елемент
  state.board[blankIdx] = state.board[nextBlank];
  state.board[nextBlank] = 0;

  state.solutionIndex++;
  state.movesMade++;

  render();
  updateUI();

  state.timerId = setTimeout(playNextMove, state.speed);
}

function stopPlayback() {
  if (state.timerId) {
    clearTimeout(state.timerId);
    state.timerId = null;
  }
  state.playing = false;
  state.paused = false;
  state.solving = false;
}

function togglePause() {
  if (!state.playing) return;

  state.paused = !state.paused;

  if (state.paused) {
    if (state.timerId) {
      clearTimeout(state.timerId);
      state.timerId = null;
    }
    setMessage('Пауза.');
  } else {
    setMessage('Продовжую...');
    playNextMove();
  }

  updateUI();
}

/* ВІДОБРАЖЕННЯ */

function render() {
  const boardEl = document.getElementById('board');
  boardEl.innerHTML = '';

  for (let i = 0; i < 16; i++) {
    const val = state.board[i];
    const tile = document.createElement('div');
    tile.className = 'tile';
    tile.dataset.index = i;

    if (val === 0) {
      tile.classList.add('blank');
      tile.textContent = '';
    } else {
      tile.textContent = val;
      if (val === GOAL[i]) tile.classList.add('correct');
    }

    if (state.selectedTileIndex === i) {
      tile.classList.add('selected');
    }

    tile.addEventListener('click', () => onTileClick(i));

    boardEl.appendChild(tile);
  }
}

function onTileClick(i) {
  // Під час гри/розв'язку — не даємо редагувати
  if (state.playing || state.solving) return;

  if (state.selectedTileIndex === null) {
    state.selectedTileIndex = i;
    render();
    return;
  }

  if (state.selectedTileIndex === i) {
    state.selectedTileIndex = null;
    render();
    return;
  }

  // Обмін двох плиток (можна будь-яких)
  const a = state.selectedTileIndex;
  const b = i;
  [state.board[a], state.board[b]] = [state.board[b], state.board[a]];
  state.selectedTileIndex = null;
  // Ручна правка інвалідує будь-який знайдений розв'язок
  state.solution = null;
  state.solutionIndex = 0;
  state.movesMade = 0;
  state.solveTime = 0;
  state.solvable = isSolvable(state.board);
  if (state.solvable) {
    setMessage('Позиція розв\'язна. Натисніть «Почати».');
  } else {
    setMessage('Позиція НЕрозв\'язна. Алгоритм це виявить. Натисніть «Нова позиція» або ще раз переставте.');
  }
  render();
  updateUI();
}

function updateUI() {
  const startBtn = document.getElementById('start');
  const pauseBtn = document.getElementById('pause');

  startBtn.disabled = state.playing || state.solving;
  pauseBtn.disabled = !state.playing;
  pauseBtn.textContent = state.paused ? 'Продовжити' : 'Пауза';

  const statsEl = document.getElementById('stats');
  const parts = [`Ходів: ${state.movesMade}`];
  if (state.solution) {
    parts.push(`Розв'язок: ${state.solution.length}`);
    parts.push(`Крок: ${state.solutionIndex}/${state.solution.length}`);
  }
  if (state.solveTime > 0) {
    parts.push(`Час розв'язку: ${state.solveTime.toFixed(0)} мс`);
  }
  parts.push(`Розв'язна: ${state.solvable ? 'так' : 'ні'}`);
  statsEl.textContent = parts.join(' | ');
}

function setMessage(text) {
  document.getElementById('message').textContent = text;
}

/* ІНІЦІАЛІЗАЦІЯ */

document.getElementById('start').addEventListener('click', startSolving);
document.getElementById('pause').addEventListener('click', togglePause);
document.getElementById('regen').addEventListener('click', () => {
  newBoard();
  setMessage('Нова позиція. Натисніть «Почати».');
});

document.getElementById('speed').addEventListener('input', (e) => {
  state.speed = Number(e.target.value);
  document.getElementById('speed-label').textContent = `${state.speed} мс`;
});

newBoard();