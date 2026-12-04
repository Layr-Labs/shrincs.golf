/-
M.Main.Keygen (KEYGEN-M). Key generation on the frozen keygen image: `_start` (s5 := entry 3; STREE(tau 0,
sel -1, path 0); PK := LV[0]; HALT(0)). Against STREE's contract taken as the explicit hypothesis
`STreeHyp` (STREE is MRED's; the statement expected is in `big/PROGRESS-MKEY.md`), for every hash function and
every secret key the run succeeds with the public key of `Spec.keygenF`, asks exactly its inputs, and stays far
below the cycle limit (`keygen_run`, `keygen_output`, `keygen_trace`, `keygen_cycles`).
-/
import ShrincsGolfCandidate.BigRung.M.Main.KeygenBlocks
import ShrincsGolfCandidate.BigRung.M.Tree.OtsKeyLoop
import ShrincsGolfCandidate.BigRung.Image.Loaded
import ShrincsGolfCandidate.BigRung.Skeleton.Trace

namespace ShrincsGolfCandidate.BigRung.M.Main.KEYGEN

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine read128)
open ShrincsGolfCandidate.BigRung.M.Tree (skOf toNat_ofNat_lt)
open ShrincsGolfCandidate.BigRung.M.Tree.OTSKEY (entryAddr)
open ShrincsGolfCandidate.BigRung.Image (keygenImage)

/-! ### STREE, as keygen uses it (no selected leaf, no path) -/

structure STreePre (i : Fin LAYERS) (s : MachineState) : Prop where
  s5 : s.getReg .x21 = entryAddr i
  loaded : Image.ELoaded i s
  tau : ((s.getReg .x11).toNat + 1) * 2 ^ (layer i).height ≤ 2 ^ 40
  nosel : s.getReg .x12 = BitVec.ofNat 64 (2 ^ 64 - 1)
  nopath : s.getReg .x13 = 0
  cb48 : s.getMem 0xb0 = 0
  cb56 : s.getMem 0xb8 = 0
  pbz : ∀ j < 6, s.getMem (BitVec.ofNat 64 (1232 + 8 * j)) = 0
  nbz : ∀ j < 3, s.getMem (BitVec.ofNat 64 (232 + 8 * j)) = 0
  link : (s.getReg .x3).toNat % 2 = 0

/-- The tree STREE builds without a selected leaf: `Spec.otsTree` of layer `i`, tree `a1`. -/
def treeProg (i : Fin LAYERS) (s : MachineState) : Prog (BitVec 128 × List (BitVec 129) × List (BitVec 128)) :=
  otsTree (frozen.layer i) (skOf s) i (s.getReg .x11).toNat 0 none

/-- **STREE statement expected by keygen `_start`.** -/
structure STreeHyp (image : Image) where
  entry : Word
  steps : Fin LAYERS → ℕ
  cycles : Fin LAYERS → ℕ
  sbound : ∀ i, steps i < 2 ^ 35
  bound : ∀ i, cycles i < 2 ^ 35
  contract : ∀ (H : Hash) (i : Fin LAYERS), Routine H image entry .x3 (STreePre i)
    (fun _ => steps i) (fun _ => cycles i) (fun s => qtrace H (treeProg i s))
    (fun s t => read128 t (BitVec.ofNat 64 8192) = (eval H (treeProg i s)).1)

/-! ### The initial state of keygen -/

theorem wbw_pc (b : Word) : ∀ (l : List (BitVec 8)) (s : MachineState), (s.writeBytesAsWords b l).pc = s.pc := by
  intro l
  induction h : l.length using Nat.strong_induction_on generalizing l b with
  | _ n ih =>
    intro s
    match l with
    | [] => simp [MachineState.writeBytesAsWords]
    | x :: xs =>
      rw [MachineState.writeBytesAsWords]
      rw [ih _ (by simp at h ⊢; omega) _ _ rfl]
      rfl

def s0 (sk : SecretKey) : MachineState := initialState Image.submission .keygen sk

theorem wbw_getReg (b : Word) (r : Reg) : ∀ (l : List (BitVec 8)) (s : MachineState),
    (s.writeBytesAsWords b l).getReg r = s.getReg r := by
  intro l
  induction h : l.length using Nat.strong_induction_on generalizing l b with
  | _ n ih =>
    intro s
    match l with
    | [] => simp [MachineState.writeBytesAsWords]
    | x :: xs =>
      rw [MachineState.writeBytesAsWords]
      rw [ih _ (by simp at h ⊢; omega) _ _ rfl]
      cases r <;> rfl

/-- `a1` and `a3` are zero at reset (keygen's `_start` does not set them). -/
theorem s0_args (sk : SecretKey) : (s0 sk).getReg .x11 = 0 ∧ (s0 sk).getReg .x13 = 0 := by
  have hr : ∀ (s : MachineState) (v : Word), (s.setReg .x2 v).getReg .x11 = s.getReg .x11 ∧
      (s.setReg .x2 v).getReg .x13 = s.getReg .x13 := fun s v => ⟨rfl, rfl⟩
  simp only [s0, initialState, inputBuffers, List.foldl_cons, List.foldl_nil]
  rw [(hr _ _).1, (hr _ _).2, wbw_getReg, wbw_getReg, wbw_getReg, wbw_getReg]
  exact ⟨rfl, rfl⟩

theorem s0_pc (sk : SecretKey) : (s0 sk).pc = 0x1000 := by
  have hr : ∀ (s : MachineState) (r : Reg) (v : Word), (s.setReg r v).pc = s.pc := by
    intro s r v; cases r <;> rfl
  simp only [s0, initialState, hr, inputBuffers, List.foldl_cons, List.foldl_nil, wbw_pc]
  rfl

theorem encoded_word {n : Nat} (value : Bytes n) (k : Nat) (hk : 8 * k + 8 ≤ n) :
    bytesToWordLE (((bytes value).drop (8 * k)).take 8) = value.extractLsb' (64 * k) 64 := by
  simp (disch := omega) [bytesToWordLE, bytes, List.getElem?_range]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp (disch := omega) [Nat.mul_add, Nat.add_assoc]
  all_goals (congr 1; omega)

theorem s0_eq (sk : SecretKey) : s0 sk =
    (initialMachine.writeBytesAsWords (BitVec.ofNat 64 32) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (2 ^ 24)) := by
  have hD : dataBase (Image.submission.image .keygen) = 2 ^ 24 := Image.dataBase_keygen
  have hl : (Image.submission.image .keygen).data = [] := rfl
  simp only [s0, initialState, inputBuffers, List.foldl_cons, List.foldl_nil, hD, hl]
  rw [show initialMachine.writeBytesAsWords (BitVec.ofNat 64 (2 ^ 24)) [] = initialMachine by
    simp [MachineState.writeBytesAsWords]]
  rfl

theorem bytes_len (sk : SecretKey) : (bytes sk).length = 32 := by simp [bytes]

theorem s0_zero (sk : SecretKey) (a : Word) (ha : a.toNat < 32 ∨ (64 ≤ a.toNat ∧ a.toNat < Rv.DATA.base)) :
    (s0 sk).getMem a = 0 := by
  rw [s0_eq, Image.getMem_setReg, Image.wbw_frame _ _ _ (by rw [bytes_len]; norm_num) _
    (by rw [bytes_len]; omega)]
  rfl

theorem s0_sk (sk : SecretKey) (j : ℕ) (hj : j < 4) :
    (s0 sk).getMem (BitVec.ofNat 64 (32 + 8 * j)) = sk.extractLsb' (64 * j) 64 := by
  rw [s0_eq, Image.getMem_setReg, (Image.wbw_getMem _ _ _ (by rw [bytes_len]; norm_num)).1 j
    (by rw [bytes_len]; omega), encoded_word _ _ (by omega)]

theorem skOf_s0 (sk : SecretKey) : skOf (s0 sk) = sk := by
  have e := fun j hj => s0_sk sk j hj
  have e0 := e 0 (by norm_num); have e1 := e 1 (by norm_num); have e2 := e 2 (by norm_num)
  have e3 := e 3 (by norm_num)
  simp only [Nat.mul_zero, Nat.add_zero] at e0
  unfold skOf
  rw [show (0x20 : Word) = BitVec.ofNat 64 32 from rfl, show (0x28 : Word) = BitVec.ofNat 64 (32 + 8 * 1) from rfl,
    show (0x30 : Word) = BitVec.ofNat 64 (32 + 8 * 2) from rfl,
    show (0x38 : Word) = BitVec.ofNat 64 (32 + 8 * 3) from rfl, e0, e1, e2, e3]
  apply BitVec.eq_of_toNat_eq
  simp only [wordsToNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have := sk.isLt
  omega

/-! ### The run -/

theorem keygenF_eq (sk : SecretKey) :
    keygenF sk = (otsTree (frozen.layer 3) sk 3 0 0 none >>= fun r => pure r.1) := rfl

theorem read_pk (t : MachineState) :
    readBuffer t 64 16 = t.getMem 72 ++ t.getMem 64 := by
  change readBuffer t (64 : Word).toNat (8 * 2) = _
  rw [readBuffer_eq_words _ (64 : Word) 2 (by decide) (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [MachineState.readWords, wordsToNat, BitVec.toNat_ofNat, BitVec.toNat_append]
  have h1 := (t.getMem 64).isLt; have h2 := (t.getMem (64 + 8)).isLt
  rw [show (64 : Word) + 8 = 72 from rfl] at h2 ⊢
  rw [← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq]
  omega

/-- Keygen from `_start` to the HALT `ecall`: the inputs of `Spec.keygenF`, the public key in PK. -/
theorem keygen_reaches (hS : STreeHyp keygenImage) (he : hS.entry = kb.streeEntry) (H : Hash)
    (sk : SecretKey) :
    ∃ t, Reaches H keygenImage (s0 sk) t (20 + hS.steps 3 + 7) (20 + hS.cycles 3 + 7) (qtrace H (keygenF sk)) ∧
      fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧
      readBuffer t 64 16 = eval H (keygenF sk) := by
  obtain ⟨t1, st1, pc1, a21, a11, a12, a13, a3, mm0⟩ := kb.call (s0 sk) (s0_pc sk) (by rw [s0_eq, Image.getReg_setReg_x2]; rfl)
  rw [(s0_args sk).1] at a11
  rw [(s0_args sk).2] at a13
  have mm1 : ∀ a : Word, a.toNat < 16776288 → t1.getMem a = (s0 sk).getMem a := fun a ha => by
    rw [mm0, kmem_low _ _ ha]
  have z : ∀ x, 64 ≤ x → x < Rv.DATA.base → t1.getMem (BitVec.ofNat 64 x) = 0 := fun x h1 h2 => by
    have hx : x < 2 ^ 64 := by simp [Rv.DATA] at h2; omega
    rw [mm1 _ (by rw [toNat_ofNat_lt hx]; simp [Rv.DATA] at h2; omega)]; exact s0_zero sk _ (Or.inr (by rw [toNat_ofNat_lt (by simp [Rv.DATA] at h2 ⊢; omega)]; omega))
  have pre : STreePre 3 t1 := by
    refine ⟨?_, fun k hk h4 h5 => ?_, ?_, ?_, a13, z 176 (by norm_num) (by decide),
      z 184 (by norm_num) (by decide), fun j hj => z _ (by omega) (by simp [Rv.DATA]; omega),
      fun j hj => z _ (by omega) (by simp [Rv.DATA]; omega), ?_⟩
    · rw [a21, s0_eq, Image.getReg_setReg_x2]; rfl
    · rw [mm0]
      interval_cases k
      all_goals first | exact absurd rfl h4 | exact absurd rfl h5 | rfl
    · rw [a11]; decide
    · rw [a12]; rfl
    · rw [a3]; exact kb.even
  obtain ⟨t2, r2, pc2, post2⟩ := (hS.contract H 3).call (Reaches.of_steps (H := H) st1) (by rw [pc1, he]) pre
  rw [a3] at pc2
  obtain ⟨t3, st3, ecall3, x5, x10, mm3⟩ := kb.out t2 pc2
  have hsk : skOf t1 = sk := by
    rw [← skOf_s0 sk]; unfold skOf
    rw [mm1 _ (by decide), mm1 _ (by decide), mm1 _ (by decide), mm1 _ (by decide)]
  have htree : treeProg 3 t1 = otsTree (frozen.layer 3) sk 3 0 0 none := by
    unfold treeProg; rw [hsk, a11]; rfl
  refine ⟨t3, (r2.trans (Reaches.of_steps st3)).of_eq rfl rfl ?_, ecall3, x5, x10, ?_⟩
  · rw [htree, keygenF_eq, qtrace_bind]; simp
  · rw [read_pk, mm3, mm3, if_pos rfl, if_neg (by decide), if_pos rfl, keygenF_eq, eval_bind, eval_pure,
      ← htree, ← post2]
    rfl

/-- **The keygen execution**: it halts with success in a state whose PK holds `Spec.keygenF`'s key, after
`20 + C + 7 + 1` cycles, having asked exactly `Spec.keygenF`'s inputs. -/
theorem keygen_exec (hS : STreeHyp keygenImage) (he : hS.entry = kb.streeEntry) (H : Hash) (sk : SecretKey) :
    ∃ t, evalWithAnswerFn H (Riscv.execute keygenImage CYCLE_LIMIT (s0 sk)) =
        { exit := .success, state := t, cycles := 20 + hS.cycles 3 + 7 + 1,
          compressions := Base.traceBlocks (qtrace H (keygenF sk)) } ∧
      Base.queryTrace H (Riscv.execute keygenImage CYCLE_LIMIT (s0 sk)) = qtrace H (keygenF sk) ∧
      readBuffer t 64 16 = eval H (keygenF sk) := by
  obtain ⟨t, r, ec, x5, x10, out⟩ := keygen_reaches hS he H sk
  have hk := hS.sbound 3
  have hfuel : CYCLE_LIMIT = (CYCLE_LIMIT - 1 - (20 + hS.steps 3 + 7)) + 1 + (20 + hS.steps 3 + 7) := by
    unfold CYCLE_LIMIT; omega
  obtain ⟨he1, he2⟩ := r.halt ec x5 x10 (CYCLE_LIMIT - 1 - (20 + hS.steps 3 + 7))
  rw [← hfuel] at he1 he2
  exact ⟨t, he1, he2, out⟩

theorem run_unfold (sk : SecretKey) :
    Skeleton.submission.run .keygen sk = (do
      let e ← Riscv.execute keygenImage CYCLE_LIMIT (s0 sk)
      return ⟨if e.exit = .success then some (readBuffer e.state 64 16) else none, e.cycles, e.compressions⟩) := by
  rw [Skeleton.submission_eq_image]; rfl

theorem keygen_output (hS : STreeHyp keygenImage) (he : hS.entry = kb.streeEntry) (H : Hash) (sk : SecretKey) :
    (evalWithAnswerFn H (Skeleton.submission.run .keygen sk)).output =
      evalWithAnswerFn H (Skeleton.Spec.program .keygen sk) := by
  obtain ⟨t, h1, -, h3⟩ := keygen_exec hS he H sk
  rw [run_unfold, evalWithAnswerFn_bind, h1]
  simp only [Skeleton.Spec.program, Skeleton.Spec.keygen, evalWithAnswerFn_bind, evalWithAnswerFn_pure, if_true]
  rw [h3]; rfl

theorem keygen_trace (hS : STreeHyp keygenImage) (he : hS.entry = kb.streeEntry) (H : Hash) (sk : SecretKey) :
    Skeleton.queryTrace H (Skeleton.submission.run .keygen sk) =
      Skeleton.queryTrace H (Skeleton.Spec.program .keygen sk) := by
  obtain ⟨t, -, h2, -⟩ := keygen_exec hS he H sk
  rw [run_unfold, Skeleton.queryTrace_bind, Skeleton.queryTrace_pure, List.append_nil]
  simp only [Skeleton.Spec.program, Skeleton.Spec.keygen]
  rw [Skeleton.queryTrace_bind, Skeleton.queryTrace_pure, List.append_nil]
  exact h2

theorem keygen_cycles (hS : STreeHyp keygenImage) (he : hS.entry = kb.streeEntry) (H : Hash) (sk : SecretKey) :
    (evalWithAnswerFn H (Skeleton.submission.run .keygen sk)).cycles < CYCLE_LIMIT := by
  obtain ⟨t, h1, -, -⟩ := keygen_exec hS he H sk
  rw [run_unfold, evalWithAnswerFn_bind, h1]
  have := hS.bound 3
  simp only [evalWithAnswerFn_pure]
  show 20 + hS.cycles 3 + 7 + 1 < 2 ^ 36
  omega

end ShrincsGolfCandidate.BigRung.M.Main.KEYGEN

#print axioms ShrincsGolfCandidate.BigRung.M.Main.KEYGEN.keygen_output
#print axioms ShrincsGolfCandidate.BigRung.M.Main.KEYGEN.keygen_trace
#print axioms ShrincsGolfCandidate.BigRung.M.Main.KEYGEN.keygen_cycles
