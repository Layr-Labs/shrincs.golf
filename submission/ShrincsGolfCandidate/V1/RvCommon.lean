import ShrincsGolfCandidate.V1.Images
import ShrincsGolfCandidate.V1.Spec
import ShrincsGolfCandidate.V1.RvTactic

namespace ShrincsGolfCandidate.V1.RvCommon

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Requests

set_option maxRecDepth 4096

/-- An answer tape allows a query to receive different answers at different occurrences. -/
abbrev Tape := Nat → Query → BitVec 256

/-- Execute ordinary instructions and bounded HASH calls, recording all three costs. -/
inductive Trace (image : Image) (answer : Tape) :
    Nat → MachineState → Nat → Nat → Nat → Nat → MachineState → Prop where
  | empty (i s) : Trace image answer i s 0 0 0 0 s
  | ordinary {i s t u k c b q k' c'} (step : Steps image s k' c' t)
      (tail : Trace image answer i t k c b q u) :
      Trace image answer i s (k + k') (c' + c) b q u
  | hash {i s u k c b q}
      (fetchEcall : fetch image s = some (.base .ECALL))
      (service : s.getReg .x5 = 0)
      (valid : hashArgumentsValid s = true)
      (bounded : (hashInput s).1 < 6)
      (tail : Trace image answer (i + 1) (writeHash s (answer i (hashInput s))) k c b q u) :
      Trace image answer i s (k + 1) (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks + c)
        ((hashInput s).blocks + b) (q + 1) u

theorem Trace.trans {image : Image} {answer : Tape} {i s t u k c b q k' c' b' q'}
    (first : Trace image answer i s k c b q t)
    (last : Trace image answer (i + q) t k' c' b' q' u) :
    Trace image answer i s (k' + k) (c + c') (b + b') (q + q') u := by
  induction first with
  | empty => simpa using last
  | ordinary step tail ih =>
      simpa only [Nat.add_assoc] using Trace.ordinary step (ih last)
  | @hash i s t k c b q hf hs hv hb tail ih =>
      have h := Trace.hash hf hs hv hb (ih (by
        convert last using 1
        omega))
      convert h using 1 <;> omega

/-- Interpret a computation on one tape and check the sizes of its queries. -/
def boundedOn {α : Type} (p : OracleComp HashSpec α) (answer : Tape) : Nat → Bool :=
  OracleComp.construct (fun _ _ => true)
    (fun q _ next i => decide (q.1 < 6) && next (answer i q) (i + 1)) p

theorem allQueriesBounded_of_tapes {α : Type} (p : OracleComp HashSpec α)
    (i : Nat) (h : ∀ answer, boundedOn p answer i = true) :
    Spec.AllQueriesBounded p := by
  induction p using OracleComp.inductionOn generalizing i with
  | pure a => exact Spec.allQueriesBounded_pure a
  | query_bind q f ih =>
      have step (answer : Tape) :
          (decide (q.1 < 6) && boundedOn (f (answer i q)) answer (i + 1)) = true := h answer
      refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp (step fun _ _ => 0)).1, fun a => ?_⟩
      apply ih a (i + 1)
      intro answer
      let splice : Tape := fun n q => if n = i then a else answer n q
      have agree {n : Nat} (hn : i < n) :
          boundedOn (f a) splice n = boundedOn (f a) answer n := by
        induction f a using OracleComp.inductionOn generalizing n with
        | pure x => rfl
        | query_bind q g ih =>
            change (decide (q.1 < 6) && boundedOn (g (splice n q)) splice (n + 1)) =
              (decide (q.1 < 6) && boundedOn (g (answer n q)) answer (n + 1))
            rw [show splice n q = answer n q from if_neg (by omega), ih _ (by omega)]
      simpa only [splice, if_pos rfl, agree (Nat.lt_succ_self i)] using
        (Bool.and_eq_true_iff.mp (step splice)).2

@[simp] theorem boundedOn_map {α β : Type} (f : α → β) (p : OracleComp HashSpec α)
    (answer : Tape) (i : Nat) :
    boundedOn (f <$> p) answer i = boundedOn p answer i := by
  rw [map_eq_bind_pure_comp]
  induction p using OracleComp.inductionOn generalizing i with
  | pure a => rfl
  | query_bind q g ih =>
      rw [bind_assoc]
      change (decide (q.1 < 6) && boundedOn (g (answer i q) >>= _) answer (i + 1)) =
        (decide (q.1 < 6) && boundedOn (g (answer i q)) answer (i + 1))
      rw [ih]

theorem Trace.boundedOn {image : Image} {answer : Tape} {i s k c b q t}
    (path : Trace image answer i s k c b q t) (fuel : Nat)
    (last : boundedOn (execute image fuel t) answer (i + q) = true) :
    boundedOn (execute image (fuel + k) s) answer i = true := by
  induction path with
  | empty => exact last
  | ordinary steps tail ih =>
      rw [← Nat.add_assoc, steps.execute, boundedOn_map]
      exact ih last
  | @hash i s t k c b q hf hs hv hb tail ih =>
      rw [← Nat.add_assoc, execute_hash _ hf hs hv]
      change (decide ((hashInput s).1 < 6) &&
        RvCommon.boundedOn (_ <$> execute image _ (writeHash s (answer i (hashInput s)))) answer (i + 1)) = true
      have index : i + 1 + q = i + (q + 1) := by omega
      rw [boundedOn_map, ih (index ▸ last)]
      simp [hb]

theorem hashCalls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    Spec.hashCalls h (f <$> p) = Spec.hashCalls h p := by
  rw [map_eq_bind_pure_comp, Spec.hashCalls_bind]
  simp [Spec.hashCalls_pure]

theorem evalWithAnswerFn_map' {α β : Type} (h : Hash) (f : α → β)
    (p : OracleComp HashSpec α) :
    evalWithAnswerFn h (f <$> p) = f (evalWithAnswerFn h p) := by
  rw [map_eq_bind_pure_comp, evalWithAnswerFn_bind]
  rfl

theorem Trace.evaluate {image : Image} {h : Hash} {i s k c b q t}
    (path : Trace image (fun _ => h) i s k c b q t) (fuel : Nat) :
    evalWithAnswerFn h (execute image (fuel + k) s) =
      (evalWithAnswerFn h (execute image fuel t)).charge c b ∧
    Spec.hashCalls h (execute image (fuel + k) s) =
      q + Spec.hashCalls h (execute image fuel t) := by
  have aux (answer : Tape) {i s k c b q t}
      (path : Trace image answer i s k c b q t) (ha : answer = fun _ => h) :
      evalWithAnswerFn h (execute image (fuel + k) s) =
        (evalWithAnswerFn h (execute image fuel t)).charge c b ∧
      Spec.hashCalls h (execute image (fuel + k) s) =
        q + Spec.hashCalls h (execute image fuel t) := by
    induction path with
    | empty => simp
    | ordinary steps tail ih =>
        rw [← Nat.add_assoc, steps.execute, hashCalls_map, evalWithAnswerFn_map', ih.1, ih.2]
        simp
    | @hash i s t k c b q hf hs hv hb tail ih =>
        rw [← Nat.add_assoc, execute_hash _ hf hs hv, evalWithAnswerFn_bind,
          Spec.hashCalls_bind]
        change evalWithAnswerFn h (_ <$> execute image (fuel + k) (writeHash s (h (hashInput s)))) = _ ∧
          1 + Spec.hashCalls h (_ <$> execute image (fuel + k) (writeHash s (h (hashInput s)))) = _
        rw [← show answer i (hashInput s) = h (hashInput s) by rw [ha]]
        rw [evalWithAnswerFn_map', hashCalls_map, ih.1, ih.2]
        simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  exact aux _ path rfl

theorem execute_halt {image : Image} {s : MachineState} (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (service : s.getReg .x5 = 1) :
    execute image (fuel + 1) s =
      pure ⟨if s.getReg .x10 = 0 then .success else .failure, s, 1, 0⟩ := by
  simp [execute, hf, service]

theorem path_steps {cfg : Config} {image : Image} {stop start : Word} {fuel : Nat}
    {σ : SymState} {r : Result} {s : MachineState}
    (run : pathRun cfg image stop fuel start σ = some r)
    (obl : r.obligs s) (entry : σ.toState s start = s) :
    Steps image s r.steps r.cycles (r.toState s) := by
  simpa only [entry] using
    (pathRun_sound cfg image stop s _ _ _ _ run ((Oblig.all_iff s _).mp obl)).1

theorem path_ecall {cfg : Config} {image : Image} {stop start : Word} {fuel : Nat}
    {σ : SymState} {r : Result} {s : MachineState}
    (run : pathRun cfg image stop fuel start σ = some r)
    (obl : r.obligs s) (h : r.stop = .ecall) :
    fetch image (r.toState s) = some (.base .ECALL) :=
  (pathRun_sound cfg image stop s _ _ _ _ run ((Oblig.all_iff s _).mp obl)).2.2 h


/-- Reassemble the low `8 * n` bits of a natural number from its bytes. -/
private theorem byte_sum (x : Nat) (n : Nat) :
    (∑ i ∈ Finset.range n, (x / 2 ^ (8 * i) % 256) * 2 ^ (8 * i)) =
      x % 2 ^ (8 * n) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, show 8 * (n + 1) = 8 * n + 8 by omega, pow_add]
      conv_rhs =>
        rw [← Nat.mod_add_div (x % (2 ^ (8 * n) * 2 ^ 8)) (2 ^ (8 * n)),
          Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]
      rw [Nat.mul_comm (2 ^ (8 * n))]
      rfl

theorem wordAt_toNat (base i : Nat) (j : Fin 8) (align : base % 8 = 0)
    (bound : base + 8 * i + j < 2 ^ 64) :
    (alignToDword (BitVec.ofNat 64 (base + 8 * i + j))).toNat = base + 8 * i := by
  have hj := j.isLt
  rw [Rv.alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  omega

theorem byteAt_toNat (s : MachineState) (base i j : Nat) (hj : j < 8)
    (align : base % 8 = 0) (bound : base + 8 * i + j < 2 ^ 64) :
    (s.getByte (BitVec.ofNat 64 (base + 8 * i + j))).toNat =
      (s.getMem (BitVec.ofNat 64 (base + 8 * i))).toNat / 2 ^ (8 * j) % 256 := by
  have hword : alignToDword (BitVec.ofNat 64 (base + 8 * i + j)) =
      BitVec.ofNat 64 (base + 8 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [wordAt_toNat base i ⟨j, hj⟩ align bound, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hoff : byteOffset (BitVec.ofNat 64 (base + 8 * i + j)) = j := by
    rw [Rv.byteOffset_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    omega
  rw [MachineState.getByte, hword, hoff]
  simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.mul_comm j 8]

private theorem readBuffer_word_sum (s : MachineState) (base m : Nat)
    (align : base % 8 = 0) (bound : base + 8 * m ≤ 2 ^ 64) :
    (∑ i ∈ Finset.range (8 * m), (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i)) =
      ∑ i ∈ Finset.range m, (s.getMem (BitVec.ofNat 64 (base + 8 * i))).toNat * 2 ^ (64 * i) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have bound' : base + 8 * m ≤ 2 ^ 64 := by omega
      rw [show 8 * (m + 1) = 8 * m + 8 by omega, Finset.sum_range_add,
        Finset.sum_range_succ
          (fun i => (s.getMem (BitVec.ofNat 64 (base + 8 * i))).toNat * 2 ^ (64 * i)) m,
        ih bound']
      apply congrArg (fun x => (∑ i ∈ Finset.range m,
        (s.getMem (BitVec.ofNat 64 (base + 8 * i))).toNat * 2 ^ (64 * i)) + x)
      let w := (s.getMem (BitVec.ofNat 64 (base + 8 * m))).toNat
      calc
        _ = ∑ j ∈ Finset.range 8, (w / 2 ^ (8 * j) % 256 * 2 ^ (8 * j)) * 2 ^ (64 * m) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj8 := Finset.mem_range.mp hj
          rw [show base + (8 * m + j) = base + 8 * m + j by omega,
            byteAt_toNat s base m j hj8 align (by omega)]
          rw [show 8 * (8 * m + j) = 8 * j + 64 * m by omega, pow_add, Nat.mul_assoc]
        _ = w * 2 ^ (64 * m) := by
          rw [← Finset.sum_mul, byte_sum, show 8 * 8 = 64 by decide,
            Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem readBuffer_packWords (s : MachineState) (base m : Nat)
    (align : base % 8 = 0) (bound : base + 8 * m ≤ 2 ^ 64) :
    readBuffer s base (8 * m) =
      packWords m (fun j => s.getMem (BitVec.ofNat 64 (base + 8 * j))) := by
  unfold readBuffer packWords
  simp only
  rw [Fin.sum_univ_eq_sum_range
    (fun j : Nat => (s.getMem (BitVec.ofNat 64 (base + 8 * j))).toNat * 2 ^ (64 * j)),
    readBuffer_word_sum s base m align bound]

theorem hashInput_words (s : MachineState) (base n : Nat)
    (source : s.getReg .x10 = BitVec.ofNat 64 base)
    (len : s.getReg .x11 = BitVec.ofNat 64 (64 * (n + 1)))
    (align : base % 8 = 0) (bound : base + 64 * (n + 1) < 2 ^ 64) :
    hashInput s = ⟨n, BitVec.ofNat _ (∑ j : Fin (8 * (n + 1)),
      (s.getMem (BitVec.ofNat 64 (base + 8 * j))).toNat * 2 ^ (64 * j.val))⟩ := by
  have hn : (64 * (n + 1)) / 64 - 1 = n := by omega
  have hb : (BitVec.ofNat 64 base).toNat = base :=
    Nat.mod_eq_of_lt (by omega)
  have hl : (BitVec.ofNat 64 (64 * (n + 1))).toNat = 64 * (n + 1) :=
    Nat.mod_eq_of_lt (by omega)
  have hn' : (s.getReg .x11).toNat / 64 - 1 = n := by rw [len, hl, hn]
  unfold hashInput
  dsimp only
  rw [hn', source, hb]
  apply congrArg (Sigma.mk n)
  unfold readBuffer
  simp only [Fin.sum_univ_eq_sum_range
    (fun j : Nat => (s.getMem (BitVec.ofNat 64 (base + 8 * j))).toNat * 2 ^ (64 * j))]
  have heq : 64 * (n + 1) = 8 * (8 * (n + 1)) := by omega
  rw [← readBuffer_word_sum s base (8 * (n + 1)) align (by omega)]
  exact congrArg (BitVec.ofNat (8 * (64 * (n + 1))))
    (congrArg (fun m => ∑ i ∈ Finset.range m,
      (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i)) heq)

set_option exponentiation.threshold 4096 in
theorem hashInput_block1 (s : MachineState)
    (source : s.getReg .x10 = 0x2000) (len : s.getReg .x11 = 64) :
    hashInput s = qBlock1 (s.getMem 0x2000) (s.getMem 0x2008)
      (s.getMem 0x2010) (s.getMem 0x2018) (s.getMem 0x2020) (s.getMem 0x2028)
      (s.getMem 0x2030) (s.getMem 0x2038) := by
  rw [hashInput_words s 0x2000 0 source len (by decide) (by decide)]
  rfl


theorem qBlock1_congr {a b c d e f g h a' b' c' d' e' f' g' h' : Word}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (he : e = e') (hf : f = f') (hg : g = g') (hh : h = h') :
    qBlock1 a b c d e f g h = qBlock1 a' b' c' d' e' f' g' h' := by
  subst a' b' c' d' e' f' g' h'
  rfl

theorem hashInput_block3 (s : MachineState) (w0 w1 : Word) (roots : Fin 9 → Node)
    (source : s.getReg .x10 = 0x2000) (len : s.getReg .x11 = 192)
    (words : ∀ i : Fin 24, s.getMem (BitVec.ofNat 64 (0x2000 + 8 * i.val)) =
      if i.val = 0 then w0
      else if i.val = 1 then w1
      else if h : i.val < 20 then
        let k : Fin 9 := ⟨(i.val - 2) / 2, by omega⟩
        if (i.val - 2) % 2 = 0 then (roots k).1 else (roots k).2
      else 0) :
    hashInput s = qBlock3 w0 w1 roots := by
  rw [hashInput_words s 0x2000 2 source len (by decide) (by decide)]
  unfold qBlock3 packWords
  refine congrArg (fun sum => (⟨2, BitVec.ofNat 1536 sum⟩ : Query)) ?_
  exact Finset.sum_congr rfl fun i _ => congrArg (fun w : Word => w.toNat * 2 ^ (64 * i.val)) (words i)

theorem hashInput_block6 (s : MachineState) (w0 w1 : Word) (ends : Fin 22 → Node)
    (source : s.getReg .x10 = 0x2000) (len : s.getReg .x11 = 384)
    (words : ∀ i : Fin 48, s.getMem (BitVec.ofNat 64 (0x2000 + 8 * i.val)) =
      if i.val = 0 then w0
      else if i.val = 1 then w1
      else if h : i.val < 46 then
        let c : Fin 22 := ⟨(i.val - 2) / 2, by omega⟩
        if (i.val - 2) % 2 = 0 then (ends c).1 else (ends c).2
      else 0) :
    hashInput s = qBlock6 w0 w1 ends := by
  rw [hashInput_words s 0x2000 5 source len (by decide) (by decide)]
  unfold qBlock6 packWords
  refine congrArg (fun sum => (⟨5, BitVec.ofNat 3072 sum⟩ : Query)) ?_
  exact Finset.sum_congr rfl fun i _ => congrArg (fun w : Word => w.toNat * 2 ^ (64 * i.val)) (words i)

def nodeAt (s : MachineState) (a : Word) : Node :=
  (s.getMem a, s.getMem (a + 8))

theorem result_frame_above (r : Result) (s : MachineState) (boundary : Nat) (a : Word)
    (bound : boundary ≤ a.toNat)
    (writes : ∀ p ∈ r.st.mem, (p.1.eval s).toNat < boundary) :
    (r.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp neq
  have hw := writes p hp
  rw [← neq] at hw
  omega

theorem result_frame_const_above (r : Result) (s : MachineState) (boundary : Nat) (a : Word)
    (bound : boundary ≤ a.toNat)
    (writes : r.st.mem.all (fun p => p.1.base.isNone && decide (p.1.off.toNat < boundary)) = true) :
    (r.toState s).getMem a = s.getMem a := by
  apply result_frame_above r s boundary a bound
  intro p hp
  rcases Bool.and_eq_true_iff.mp (List.all_eq_true.mp writes p hp) with ⟨base, below⟩
  have hn : p.1.base = none := by simpa using base
  simpa only [Addr.eval, hn] using of_decide_eq_true below

theorem result_frame_outside_constants (r : Result) (s : MachineState) (low high : Nat) (a : Word)
    (bound : a.toNat < low ∨ high ≤ a.toNat)
    (writes : r.st.mem.all (fun p =>
      p.1.base.isNone && (decide (low ≤ p.1.off.toNat) && decide (p.1.off.toNat < high))) = true) :
    (r.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp eq
  rcases Bool.and_eq_true_iff.mp (List.all_eq_true.mp writes p hp) with ⟨base, interval⟩
  rcases Bool.and_eq_true_iff.mp interval with ⟨hlo, hhi⟩
  have hn : p.1.base = none := by simpa using base
  rw [eq] at bound
  simp only [Addr.eval, hn] at bound
  have := of_decide_eq_true hlo
  have := of_decide_eq_true hhi
  omega

theorem setReg_eq_self (s : MachineState) (r : Reg) (value : Word)
    (h : s.getReg r = value) : s.setReg r value = s := by
  by_cases hr : r = .x0
  · subst r
    rfl
  · rw [Rv.setReg_of_ne _ _ hr]
    apply Rv.MachineState.ext' <;> try rfl
    funext j
    change (if j = r then value else s.regs j) = s.regs j
    by_cases hj : j = r
    · subst j
      rw [if_pos rfl, ← h]
      cases r <;> first | contradiction | rfl
    · exact if_neg hj

/-- Pin just the two fixed scratch-buffer bases in a symbolic entry state. -/
def hashBases : SymState :=
  { SymState.init with regs := (RegFile.init.set .x8 (.c 0x2000)).set .x9 (.c 0x2200) }

theorem hashBases_entry (s : MachineState) (pc : Word)
    (hp : s.pc = pc) (hsrc : s.getReg .x8 = 0x2000) (hdst : s.getReg .x9 = 0x2200) :
    hashBases.toState s pc = s := by
  let σ : SymState := { SymState.init with regs := SymState.init.regs.set .x8 (.c 0x2000) }
  calc
    hashBases.toState s pc = (σ.toState s pc).setReg .x9 0x2200 :=
      (SymState.toState_setReg σ s pc .x9 (.c 0x2200)).symm
    _ = ((SymState.init.toState s pc).setReg .x8 0x2000).setReg .x9 0x2200 :=
      congrArg (fun t => t.setReg .x9 0x2200)
        (SymState.toState_setReg SymState.init s pc .x8 (.c 0x2000)).symm
    _ = s := by
      simp only [← hp, SymState.init_toState, setReg_eq_self _ _ _ hsrc,
        setReg_eq_self _ _ _ hdst]

def pin (σ : SymState) (r : Reg) (value : Word) : SymState :=
  { σ with regs := σ.regs.set r (.c value) }

theorem pin_entry {σ : SymState} {s : MachineState} {pc : Word} {r : Reg} {value : Word}
    (entry : σ.toState s pc = s) (h : s.getReg r = value) :
    (pin σ r value).toState s pc = s :=
  (SymState.toState_setReg σ s pc r (.c value)).symm.trans
    ((congrArg (fun t => t.setReg r value) entry).trans (setReg_eq_self s r value h))

theorem hashArguments_fixed (s : MachineState)
    (h₀ : s.getReg .x10 = 0x2000) (h₁ : s.getReg .x11 = 64)
    (h₂ : s.getReg .x12 = 0x2200) : hashArgumentsValid s = true := by
  unfold hashArgumentsValid
  rw [h₀, h₁, h₂]
  decide

theorem hashArguments_digest (s : MachineState)
    (h₀ : s.getReg .x10 = 0x2000) (h₁ : s.getReg .x11 = 64)
    (h₂ : s.getReg .x12 = 0x2220) : hashArgumentsValid s = true := by
  unfold hashArgumentsValid
  rw [h₀, h₁, h₂]
  decide

theorem Trace.oneHash {image : Image} {answer : Tape} {i : Nat} {s : MachineState} {q : Query}
    (hf : fetch image s = some (.base .ECALL)) (service : s.getReg .x5 = 0)
    (valid : hashArgumentsValid s = true) (packet : hashInput s = q) (bounded : q.1 < 6) :
    Trace image answer i s 1 (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks 1
      (writeHash s (answer i q)) := by
  subst q
  exact Trace.hash hf service valid bounded (.empty _ _)

@[simp] theorem writeHash_pc (s : MachineState) (digest : BitVec 256) :
    (writeHash s digest).pc = s.pc + 4 := rfl

theorem writeHash_reg (s : MachineState) (digest : BitVec 256) (r : Reg) :
    (writeHash s digest).getReg r = s.getReg r := by
  cases r <;> rfl

theorem writeHash_words (s : MachineState) (digest : BitVec 256) (dst : Word)
    (h : s.getReg .x12 = dst) (a : Word) :
    (writeHash s digest).getMem a =
      if a = dst + 24 then digest.extractLsb' 192 64
      else if a = dst + 16 then digest.extractLsb' 128 64
      else if a = dst + 8 then digest.extractLsb' 64 64
      else if a = dst then digest.extractLsb' 0 64
      else s.getMem a := by
  unfold writeHash
  rw [h]
  simp [MachineState.writeWords, MachineState.setMem, MachineState.setPC,
    MachineState.getMem, BitVec.add_assoc]


theorem getMem_setMem (s : MachineState) (a dst value : Word) :
    (s.setMem dst value).getMem a = if a = dst then value else s.getMem a := by
  simp [MachineState.setMem, MachineState.getMem]

theorem ofNat64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

theorem ofNat64_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  exact (Nat.mul_mod a b _).symm

theorem ofNat64_lt {x y : Nat} (h : x < y) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x < BitVec.ofNat 64 y := by
  change (BitVec.ofNat 64 x).toNat < (BitVec.ofNat 64 y).toNat
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans h hy), Nat.mod_eq_of_lt hy]
    using h

theorem word_or_shift (a b k : Nat) (low : a < 2 ^ k) (fit : a + b * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< k) = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  have ha : a < 2 ^ 64 := by omega
  have hb : b < 2 ^ 64 := by
    have le : b ≤ b * 2 ^ k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  have hs : b * 2 ^ k < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt fit]
  rw [Nat.or_comm, Nat.mul_comm b, ← Nat.two_pow_add_eq_or_of_lt low, Nat.add_comm]

theorem ofNat64_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h
  apply hne
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    using congrArg BitVec.toNat h

/-- Word-aligned writes use the corresponding eight-byte chunk, including
    for the last, zero-padded word of a short buffer. -/
theorem written_chunk (bs : List Byte) (s : MachineState) (base addr : Nat)
    (bound : base + 8 * bs.length < 2 ^ 64) (addrBound : addr < 2 ^ 64) :
    (s.writeBytesAsWords (BitVec.ofNat 64 base) bs).getMem (BitVec.ofNat 64 addr) =
    if base ≤ addr ∧ (addr - base) % 8 = 0 ∧ addr - base < bs.length
    then bytesToWordLE ((bs.drop (addr - base)).take 8)
    else s.getMem (BitVec.ofNat 64 addr) := by
  generalize hlen : bs.length = len
  induction len using Nat.strong_induction_on generalizing bs s base with
  | h len ih =>
      cases bs with
      | nil =>
        subst len
        simp [MachineState.writeBytesAsWords_nil]
      | cons b bs =>
        subst len
        let data := b :: bs
        let pos := BitVec.ofNat 64 addr
        let atBase := BitVec.ofNat 64 base
        let init := s.setMem atBase (bytesToWordLE (data.take 8))
        have bound' : base + 8 + 8 * (data.drop 8).length < 2 ^ 64 := by
          simp only [data, List.length_drop, List.length_cons] at bound ⊢
          omega
        rw [MachineState.writeBytesAsWords.eq_2]
        change (init.writeBytesAsWords (BitVec.ofNat 64 base + BitVec.ofNat 64 8)
          (data.drop 8)).getMem pos = _
        have smaller : (data.drop 8).length < (b :: bs).length := by
          simp only [data, List.length_drop, List.length_cons]
          omega
        rw [ofNat64_add, ih _ smaller (data.drop 8) init (base + 8) bound' rfl]
        by_cases same : addr = base
        · subst addr
          simp [init, atBase, data]
        · have hskip : init.getMem pos = s.getMem pos := by
            exact (getMem_setMem _ _ _ _).trans (if_neg (ofNat64_ne addrBound (by omega) same))
          rw [hskip]
          have hcond : (base + 8 ≤ addr ∧ (addr - (base + 8)) % 8 = 0 ∧
            addr - (base + 8) < (data.drop 8).length) ↔
            (base ≤ addr ∧ (addr - base) % 8 = 0 ∧ addr - base < data.length) := by
            simp only [List.length_drop]
            omega
          change (if _ then bytesToWordLE (((data.drop 8).drop (addr - (base + 8))).take 8) else _) =
            if base ≤ addr ∧ (addr - base) % 8 = 0 ∧ addr - base < data.length
            then bytesToWordLE ((data.drop (addr - base)).take 8) else _
          by_cases h : base ≤ addr ∧ (addr - base) % 8 = 0 ∧ addr - base < data.length
          · have ht := hcond.mpr h
            have hle := ht.1
            rw [if_pos ht, if_pos h, List.drop_drop,
              show 8 + (addr - (base + 8)) = addr - base by omega]
          · rw [if_neg (fun ht => h (hcond.mp ht)), if_neg h]

theorem extract_extract {n : Nat} (x : BitVec n) (base off wide width : Nat)
    (h : off + width ≤ wide) :
    (x.extractLsb' base wide).extractLsb' off width = x.extractLsb' (base + off) width := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true_eq.mpr hi,
    decide_eq_true_eq.mpr (show off + i < wide by omega), Bool.true_and, Nat.add_assoc]

private theorem bytes_at (n : Nat) (b : Bytes n) (i : Nat) :
    (bytes b)[i]?.getD 0 = b.extractLsb' (8 * i) 8 := by
  unfold bytes
  rw [List.getElem?_map]
  by_cases hi : i < n
  · rw [List.getElem?_range hi]
    rfl
  · have hor : (List.range n)[i]? = none := List.getElem?_eq_none (by simpa using hi)
    rw [hor]
    change 0 = b.extractLsb' (8 * i) 8
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hlt : b.toNat < 2 ^ (8 * i) :=
      lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
    rfl

theorem bytes_chunk (n : Nat) (b : Bytes n) (off : Nat) :
    bytesToWordLE (((bytes b).drop off).take 8) = b.extractLsb' (8 * off) 64 := by
  have slice (j : Nat) (hj : j < 8) :
      (((bytes b).drop off).take 8)[j]?.getD 0 =
        (b.extractLsb' (8 * off) 64).extractLsb' (8 * j) 8 := by
    rw [List.getElem?_take, if_pos hj, List.getElem?_drop, bytes_at,
      extract_extract _ _ _ _ _ (by omega), Nat.mul_add]
  unfold bytesToWordLE
  rw [slice 0 (by decide), slice 1 (by decide), slice 2 (by decide), slice 3 (by decide),
    slice 4 (by decide), slice 5 (by decide), slice 6 (by decide), slice 7 (by decide)]
  generalize b.extractLsb' (8 * off) 64 = w
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [BitVec.zeroExtend]

theorem written_value (n : Nat) (b : Bytes n) (base off : Nat) (s : MachineState)
    (bound : base + 8 * n < 2 ^ 64) (align : off % 8 = 0) (inside : off < n) :
    (s.writeBytesAsWords (BitVec.ofNat 64 base) (bytes b)).getMem
      (BitVec.ofNat 64 (base + off)) = b.extractLsb' (8 * off) 64 := by
  have len : (bytes b).length = n := by simp [bytes]
  rw [written_chunk _ _ _ _ (by rw [len]; exact bound) (by omega), len]
  have sub : base + off - base = off := by omega
  rw [sub, if_pos ⟨by omega, align, inside⟩, bytes_chunk]

theorem written_frame (bs : List Byte) (s : MachineState) (base addr : Nat)
    (bound : base + 8 * bs.length < 2 ^ 64) (addrBound : addr < 2 ^ 64)
    (disjoint : addr < base ∨ base + bs.length ≤ addr) :
    (s.writeBytesAsWords (BitVec.ofNat 64 base) bs).getMem (BitVec.ofNat 64 addr) =
      s.getMem (BitVec.ofNat 64 addr) := by
  rw [written_chunk _ _ _ _ bound addrBound, if_neg (by omega)]


@[simp] theorem bytes_length {n : Nat} (b : Bytes n) : (bytes b).length = n := by
  simp [bytes]

theorem writeBytes_pc (s : MachineState) (addr : Word) (data : List Byte) :
    (s.writeBytesAsWords addr data).pc = s.pc := by
  cases data with
  | nil => rw [MachineState.writeBytesAsWords_nil]
  | cons b bs =>
    rw [MachineState.writeBytesAsWords.eq_2, writeBytes_pc]
    rfl
termination_by data.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega


private theorem bufferPc (buffers : List (Nat × List Byte)) (s : MachineState) :
    (buffers.foldl (fun t (addr, data) =>
      t.writeBytesAsWords (BitVec.ofNat 64 addr) data) s).pc = s.pc := by
  induction buffers generalizing s with
  | nil => rfl
  | cons buffer buffers ih =>
      exact (ih _).trans (writeBytes_pc s _ _)

theorem initialState_pc (submission : Submission) (program : Program)
    (input : Input submission.sizes program) :
    (initialState submission program input).pc = initialMachine.pc := by
  unfold initialState
  exact (bufferPc _ _).trans (writeBytes_pc initialMachine _ _)

namespace KeygenCopy

set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.keygenImage

set_option maxHeartbeats 1200000 in
shrincs_block compress := pathRun {} image 0 280 0x1130 hashBases

def endpointAt (s : MachineState) (c : Fin 22) : Node :=
  nodeAt s (BitVec.ofNat 64 (0x2300 + 16 * c.val))

private theorem compressHeader (leaf : Fin 256) :
    0x408 ||| (BitVec.ofNat 64 leaf.val <<< 16) = w0Hdr 0 2 4 leaf.val 0 0 := by
  have hl := leaf.isLt
  change BitVec.ofNat 64 0x408 ||| (BitVec.ofNat 64 leaf.val <<< 16) =
    BitVec.ofNat 64 (0x408 + 0x10000 * (leaf.val % 256))
  rw [Nat.mod_eq_of_lt hl, word_or_shift _ _ _ (by decide) (by omega)]
  congr 1
  omega


theorem compress_query (s : MachineState) (leaf : Fin 256)
    (index : s.getReg .x19 = BitVec.ofNat 64 leaf.val) :
    hashInput (compress.res.toState s) = reqWotsCompress 4 leaf 0 (endpointAt s) := by
  unfold reqWotsCompress
  apply hashInput_block6 _ _ _ _ rfl rfl
  intro i
  fin_cases i
  · have eq : (compress.res.toState s).getMem 0x2000 =
        0x408 ||| (s.getReg .x19 <<< 16) := rfl
    change (compress.res.toState s).getMem 0x2000 = _
    rw [eq, index, compressHeader]
    rfl
  all_goals rfl

theorem compress_trace (answer : Tape) (i : Nat) (s : MachineState) (leaf : Fin 256)
    (pc : s.pc = 0x1130) (service : s.getReg .x5 = 0)
    (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200)
    (index : s.getReg .x19 = BitVec.ofNat 64 leaf.val) :
    let q := reqWotsCompress 4 leaf 0 (endpointAt s)
    Trace image answer i s 279 1058 6 1 (writeHash (compress.res.toState s) (answer i q)) := by
  let t := compress.res.toState s
  have steps : Steps image s 278 278 t :=
    path_steps compress trivial (hashBases_entry s 0x1130 pc src dst)
  have valid : hashArgumentsValid t = true := by
    unfold hashArgumentsValid
    rw [show t.getReg .x10 = 0x2000 from rfl, show t.getReg .x11 = 384 from rfl,
      show t.getReg .x12 = 0x2200 from rfl]
    decide
  have hcall := Trace.oneHash (answer := answer) (i := i)
    (path_ecall compress (s := s) trivial rfl) (show t.getReg .x5 = 0 from service)
    valid (compress_query s leaf index) (by change 5 < 6; decide)
  exact Trace.ordinary steps hcall


theorem compressFrame (s : MachineState) (a : Word) (ha : 0x10000 ≤ a.toNat) :
    (compress.res.toState s).getMem a = s.getMem a := by
  apply result_frame_above _ _ 0x10000 _ ha
  have all : compress.res.st.mem.all (fun p =>
      p.1.base.isNone && decide (p.1.off.toNat < 0x10000)) = true := by decide
  intro p hp
  have h := List.all_eq_true.mp all p hp
  rcases Bool.and_eq_true_iff.mp h with ⟨base, bound⟩
  have none : p.1.base = none := by simpa using base
  simpa only [Addr.eval, none] using of_decide_eq_true bound

end KeygenCopy

namespace KeygenTree

set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.keygenImage

def treeBases : SymState := pin hashBases .x18 0x10000

shrincs_block treeRequest := pathRun { noAlias := true } image 0 20 0x11c0 treeBases
shrincs_block treeResult := symRunAux { noAlias := true } (Images.keygenCode.drop 132) 0x1210 8 treeBases

private theorem treeAddress32 (j : Nat) (delta : Word) :
    (BitVec.ofNat 64 j <<< 5) + delta = BitVec.ofNat 64 (j * 32) + delta := by
  have shift (x : Word) : x <<< 5 = x * (BitVec.ofNat 64 32) := BitVec.shiftLeft_eq_mul_twoPow x 5
  rw [shift, ofNat64_mul]

theorem treeAddress16 (j : Nat) (delta : Word) :
    (BitVec.ofNat 64 j <<< 4) + delta = BitVec.ofNat 64 (j * 16) + delta := by
  have shift (x : Word) : x <<< 4 = x * (BitVec.ofNat 64 16) := BitVec.shiftLeft_eq_mul_twoPow x 4
  rw [shift, ofNat64_mul]

private theorem treeRequest_obligations (s : MachineState) (j : Nat)
    (hj : j < 128) (reg : s.getReg .x21 = BitVec.ofNat 64 j) :
    treeRequest.res.obligs s := by
  simp only [treeRequest.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval,
    E.eval, BinOp.eval, reg]
  simp only [show (5#64).toNat % 64 = 5 by decide, treeAddress32, ofNat64_add]
  simp only [accessValid, rangeValid, Bool.and_eq_true_iff, decide_eq_true_eq, MEMORY_BYTES]
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  repeat' apply And.intro
  all_goals omega

private theorem treeHeader (height j : Nat) (hh : height < 256) (hj : j < 128) :
    (0x410#64 ||| (BitVec.ofNat 64 height <<< 16)) ||| (BitVec.ofNat 64 j <<< 24) =
      w0Hdr 0 4 4 height j 0 := by
  change BitVec.ofNat 64 0x410 ||| (BitVec.ofNat 64 height <<< 16) ||| (BitVec.ofNat 64 j <<< 24) =
    BitVec.ofNat 64 (0x410 + 0x10000 * (height % 256) + 0x1000000 * (j % 256))
  have hj' : j < 256 := by omega
  rw [Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hj',
    word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  congr 1
  omega


def treeNode (s : MachineState) (j : Nat) : Node :=
  nodeAt s (BitVec.ofNat 64 (0x10000 + 16 * j))

structure TreeHead (s : MachineState) (height j count : Nat) : Prop where
  pc : s.pc = if j < count then 0x11c0 else 0x1230
  service : s.getReg .x5 = 0
  source : s.getReg .x8 = 0x2000
  dest : s.getReg .x9 = 0x2200
  base : s.getReg .x18 = 0x10000
  level : s.getReg .x19 = BitVec.ofNat 64 height
  index : s.getReg .x21 = BitVec.ofNat 64 j
  limit : s.getReg .x20 = BitVec.ofNat 64 count
  word1 : s.getMem 0x2008 = 0
  word6 : s.getMem 0x2030 = 0
  word7 : s.getMem 0x2038 = 0

private theorem treeRequest_query (s : MachineState) (height j count : Nat)
    (state : TreeHead s height j count) (hh : height < 256) (hj : j < 128) :
    hashInput (treeRequest.res.toState s) =
      reqXmssNode 4 height j 0 (treeNode s (2 * j)) (treeNode s (2 * j + 1)) := by
  let t := treeRequest.res.toState s
  let base := s.getReg .x21 <<< 5
  have w0 : t.getMem 0x2000 =
      0x410#64 ||| (s.getReg .x19 <<< 16) ||| (s.getReg .x21 <<< 24) := rfl
  have w0' : t.getMem 0x2000 = w0Hdr 0 4 4 height j 0 :=
    w0.trans (by rw [state.level, state.index, treeHeader _ _ hh hj])
  have w1 : t.getMem 0x2008 = 0 := state.word1
  have w2 : t.getMem 0x2010 = s.getMem (base + 0x10000) := rfl
  have w3 : t.getMem 0x2018 = s.getMem (base + 0x10008) := rfl
  have w4 : t.getMem 0x2020 = s.getMem (base + 0x10010) := rfl
  have w5 : t.getMem 0x2028 = s.getMem (base + 0x10018) := rfl
  have w6 : t.getMem 0x2030 = 0 := state.word6
  have w7 : t.getMem 0x2038 = 0 := state.word7
  have addr (o : Nat) :
      base + BitVec.ofNat 64 o = BitVec.ofNat 64 (j * 32 + o) := by
    dsimp only [base]
    rw [state.index, treeAddress32, ofNat64_add]
  have a0 : base + 0x10000 = BitVec.ofNat 64 (0x10000 + 16 * (2 * j)) := by
    rw [show (0x10000 : Word) = BitVec.ofNat 64 0x10000 from rfl, addr]
    congr 1
    omega
  have a1 : base + 0x10008 = BitVec.ofNat 64 (0x10000 + 16 * (2 * j)) + 8 := by
    rw [show (0x10008 : Word) = BitVec.ofNat 64 0x10008 from rfl, addr,
      show (8 : Word) = BitVec.ofNat 64 8 from rfl, ofNat64_add]
    congr 1
    omega
  have a2 : base + 0x10010 = BitVec.ofNat 64 (0x10000 + 16 * (2 * j + 1)) := by
    rw [show (0x10010 : Word) = BitVec.ofNat 64 0x10010 from rfl, addr]
    congr 1
    omega
  have a3 : base + 0x10018 = BitVec.ofNat 64 (0x10000 + 16 * (2 * j + 1)) + 8 := by
    rw [show (0x10018 : Word) = BitVec.ofNat 64 0x10018 from rfl, addr,
      show (8 : Word) = BitVec.ofNat 64 8 from rfl, ofNat64_add]
    congr 1
    omega
  exact (hashInput_block1 t rfl rfl).trans
    (qBlock1_congr w0' w1 (w2.trans (congrArg s.getMem a0)) (w3.trans (congrArg s.getMem a1))
      (w4.trans (congrArg s.getMem a2)) (w5.trans (congrArg s.getMem a3)) w6 w7)


theorem treeRequest_trace (answer : Tape) (i : Nat) (s : MachineState) (height j count : Nat)
    (state : TreeHead s height j count) (hh : height < 256) (hj : j < 128) (active : j < count) :
    let q := reqXmssNode 4 height j 0 (treeNode s (2 * j)) (treeNode s (2 * j + 1))
    Trace image answer i s 20 149 1 1 (writeHash (treeRequest.res.toState s) (answer i q)) := by
  let call := treeRequest.res.toState s
  have entry := pin_entry
    (hashBases_entry s 0x11c0 (state.pc.trans (if_pos active)) state.source state.dest) state.base
  have obl := treeRequest_obligations s j hj state.index
  have steps : Steps image s 19 19 call := path_steps treeRequest obl entry
  have hcall := Trace.oneHash (answer := answer) (i := i)
    (path_ecall treeRequest obl rfl) (show call.getReg .x5 = 0 from state.service)
    (hashArguments_fixed call rfl rfl rfl) (treeRequest_query s height j count state hh hj)
    (by change 0 < 6; decide)
  exact Trace.ordinary steps hcall


end KeygenTree


namespace VerifyCopy

set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

set_option maxHeartbeats 1200000 in
shrincs_block compress := pathRun {} image 0 282 0x13b4 hashBases
shrincs_block compressAnswer := pathRun {} image 0x1428 7 0x1410 hashBases

private theorem wotsCompress_header (layer leaf : Nat) (hl : layer < 256) (hf : leaf < 256) :
    8#64 ||| (BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16) =
      w0Hdr 0 2 layer leaf 0 0 := by
  change BitVec.ofNat 64 8 ||| (BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16) =
    BitVec.ofNat 64 (8 + 256 * (layer % 256) + 65536 * (leaf % 256))
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hf,
    word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  congr 1
  omega

theorem compressQuery (s : MachineState) (layer leaf : Nat)
    (layerReg : s.getReg .x19 = BitVec.ofNat 64 layer)
    (leafReg : s.getReg .x21 = BitVec.ofNat 64 leaf)
    (layerBound : layer < 256) (leafBound : leaf < 256) :
    hashInput (compress.res.toState s) =
      reqWotsCompress layer leaf (s.getReg .x18) (KeygenCopy.endpointAt s) := by
  unfold reqWotsCompress
  apply hashInput_block6 _ _ _ _ rfl rfl
  intro i
  fin_cases i
  · have eq : (compress.res.toState s).getMem 0x2000 =
        8#64 ||| (s.getReg .x19 <<< 8) ||| (s.getReg .x21 <<< 16) := rfl
    change (compress.res.toState s).getMem 0x2000 = _
    rw [eq, layerReg, leafReg, wotsCompress_header _ _ layerBound leafBound]
    rfl
  all_goals rfl

theorem compressTrace (answer : Tape) (i : Nat) (s : MachineState) (layer leaf : Nat)
    (pc : s.pc = 0x13b4) (svc : s.getReg .x5 = 0)
    (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200)
    (layerReg : s.getReg .x19 = BitVec.ofNat 64 layer)
    (leafReg : s.getReg .x21 = BitVec.ofNat 64 leaf)
    (layerBound : layer < 256) (leafBound : leaf < 256) :
    let q := reqWotsCompress layer leaf (s.getReg .x18) (KeygenCopy.endpointAt s)
    ∃ t, Trace image answer i s 287 1066 6 1 t ∧
      t.pc = 0x1428 ∧ t.getReg .x5 = 0 ∧ t.getReg .x8 = 0x2000 ∧ t.getReg .x9 = 0x2200 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 layer ∧
      t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x21 = BitVec.ofNat 64 leaf ∧ t.getReg .x23 = 1 ∧
      (t.getReg .x14, t.getReg .x15) = loNode (answer i q) ∧
      t.getMem 0x2008 = s.getReg .x18 ∧ t.getMem 0x2030 = 0 ∧ t.getMem 0x2038 = 0 ∧
      (∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a) := by
  let q := reqWotsCompress layer leaf (s.getReg .x18) (KeygenCopy.endpointAt s)
  let call := compress.res.toState s
  let after := writeHash call (answer i q)
  let t := compressAnswer.res.toState after
  have setup : Steps image s 280 280 call :=
    path_steps compress trivial (hashBases_entry s 0x13b4 pc src dst)
  have valid : hashArgumentsValid call = true := by
    unfold hashArgumentsValid
    rw [show call.getReg .x10 = 0x2000 from rfl, show call.getReg .x11 = 384 from rfl,
      show call.getReg .x12 = 0x2200 from rfl]
    decide
  have hit := Trace.oneHash (answer := answer) (i := i)
    (path_ecall compress (s := s) trivial rfl) (show call.getReg .x5 = 0 from svc) valid
    (compressQuery s layer leaf layerReg leafReg layerBound leafBound) (by change 5 < 6; decide)
  have tail : Steps image after 6 6 t :=
    path_steps compressAnswer trivial (hashBases_entry after 0x1410 rfl rfl rfl)
  refine ⟨t, Trace.ordinary setup (hit.trans (Trace.ordinary tail (.empty _ _))),
    rfl, svc, rfl, rfl, rfl, layerReg, rfl, leafReg, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · change (after.getMem 0x2200, after.getMem 0x2208) = _
    rw [writeHash_words call (answer i q) 0x2200 rfl, writeHash_words call (answer i q) 0x2200 rfl]
    rfl
  · intro a ha
    have ne (w : Word) (hw : 0x2000 ≤ w.toNat) : a ≠ w := by
      intro h
      rw [h] at ha
      omega
    rw [result_frame_outside_constants compressAnswer.res after 0x2000 0x2220 a (Or.inl ha) (by decide)]
    rw [writeHash_words call (answer i q) 0x2200 rfl,
      if_neg (ne _ (by decide)), if_neg (ne _ (by decide)),
      if_neg (ne _ (by decide)), if_neg (ne _ (by decide))]
    exact result_frame_outside_constants compress.res s 0x2000 0x2220 a (Or.inl ha) (by decide)

end VerifyCopy

end ShrincsGolfCandidate.V1.RvCommon


