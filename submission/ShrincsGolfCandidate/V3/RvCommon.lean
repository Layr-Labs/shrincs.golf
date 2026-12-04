import ShrincsGolfCandidate.V3.Images
import ShrincsGolfCandidate.V3.Spec
import ShrincsGolfCandidate.V3.RvTactic

namespace ShrincsGolfCandidate.V3.RvCommon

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

theorem hashInput_block6 (s : MachineState) (w0 w1 : Word) (l : Nat) (hl : l ≤ 22) (ends : Fin l → Node129)
    (source : s.getReg .x10 = 0x2000) (len : s.getReg .x11 = 384)
    (words : ∀ i : Fin 48, s.getMem (BitVec.ofNat 64 (0x2000 + 8 * i.val)) =
      if h0 : i.val = 0 then w0
      else if h1 : i.val = 1 then w1
      else if h : i.val < 2 + 2 * l then
        let c : Fin l := ⟨(i.val - 2) / 2, by omega⟩
        if (i.val - 2) % 2 = 0 then (ends c).1 else (ends c).2.1.zeroExtend 64
      else if i.val = 46 then wotsTopMask ends
      else 0) :
    hashInput s = qBlock6 l hl w0 w1 ends := by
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
  { SymState.init with regs := (RegFile.init.set .x31 (.c 0x2000)).set .x3 (.c 0x2200) }

theorem hashBases_entry (s : MachineState) (pc : Word)
    (hp : s.pc = pc) (hsrc : s.getReg .x31 = 0x2000) (hdst : s.getReg .x3 = 0x2200) :
    hashBases.toState s pc = s := by
  let σ : SymState := { SymState.init with regs := SymState.init.regs.set .x31 (.c 0x2000) }
  calc
    hashBases.toState s pc = (σ.toState s pc).setReg .x3 0x2200 :=
      (SymState.toState_setReg σ s pc .x3 (.c 0x2200)).symm
    _ = ((SymState.init.toState s pc).setReg .x31 0x2000).setReg .x3 0x2200 :=
      congrArg (fun t => t.setReg .x3 0x2200)
        (SymState.toState_setReg SymState.init s pc .x31 (.c 0x2000)).symm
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

theorem block_steps {cfg : Config} {image : Image} {start : Word} {fuel : Nat}
    {σ : SymState} {r : Result} {s : MachineState}
    {code : List (BitVec 32)} (run : symRunAux cfg code start fuel σ = some r)
    (location : CodeAt image start code) (obl : r.obligs s)
    (entry : σ.toState s start = s) :
    Steps image s r.steps r.cycles (r.toState s) := by
  simpa only [entry] using
    (symRunAux_sound cfg image s _ _ _ _ _ run location ((Oblig.all_iff s _).mp obl)).1

theorem Trace.ofSteps {image : Image} {answer : Tape} {i : Nat}
    {s t : MachineState} {k c : Nat} (path : Steps image s k c t) :
    Trace image answer i s k c 0 0 t :=
  by simpa only [Nat.zero_add, Nat.add_zero] using
    Trace.ordinary path (Trace.empty (image := image) (answer := answer) i t)

theorem Trace.costs {image : Image} {answer : Tape} {i : Nat}
    {s t : MachineState} {k c b q k' c' b' q' : Nat}
    (path : Trace image answer i s k c b q t)
    (hk : k = k') (hc : c = c') (hb : b = b') (hq : q = q') :
    Trace image answer i s k' c' b' q' t := by
  subst hk hc hb hq
  exact path

theorem hashArguments_literal (s : MachineState) (len dst : Word)
    (h₀ : s.getReg .x10 = 0x2000) (h₁ : s.getReg .x11 = len)
    (h₂ : s.getReg .x12 = dst)
    (valid : hashArgumentsValid (((initialMachine.setReg .x10 0x2000).setReg .x11 len).setReg .x12 dst) = true) :
    hashArgumentsValid s = true := by
  unfold hashArgumentsValid at valid ⊢
  rwa [h₀, h₁, h₂]

theorem writeHash_frame (s : MachineState) (digest : BitVec 256) (a dst : Word)
    (hd : s.getReg .x12 = dst)
    (hne : a ≠ dst + 24 ∧ a ≠ dst + 16 ∧ a ≠ dst + 8 ∧ a ≠ dst) :
    (writeHash s digest).getMem a = s.getMem a := by
  rw [writeHash_words s digest dst hd, if_neg hne.1, if_neg hne.2.1,
    if_neg hne.2.2.1, if_neg hne.2.2.2]

theorem writeHash_frame_above (s : MachineState) (digest : BitVec 256) (a dst : Word)
    (hd : s.getReg .x12 = dst) (bound : dst.toNat + 24 < a.toNat) :
    (writeHash s digest).getMem a = s.getMem a := by
  apply writeHash_frame s digest a dst hd
  have ne (k : Word) (hk : k.toNat ≤ 24) : a ≠ dst + k := by
    intro he
    rw [he, BitVec.toNat_add] at bound
    have le := Nat.mod_le (dst.toNat + k.toNat) (2 ^ 64)
    omega
  exact ⟨ne 24 (by decide), ne 16 (by decide), ne 8 (by decide), by
    intro h
    rw [h] at bound
    omega⟩

theorem wordShl (n k : Nat) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem validDword (n : Nat) (bound : n + 8 ≤ MEMORY_BYTES) (aligned : n % 8 = 0) :
    accessValid (BitVec.ofNat 64 n) 8 = true := by
  have hmem : MEMORY_BYTES < 2 ^ 64 := by decide
  have hlt : n < 2 ^ 64 := lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega : n < n + 8) bound) hmem.le
  simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, bound,
    aligned, decide_true, Bool.and_self]

theorem wordLt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 b ↔ a < b := by
  change (BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat ↔ _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem wordUlt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  change decide ((BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem codeAt_drop (image : Image) (pc : Word) (i : Nat)
    (base : pc.toNat = 0x1000 + 4 * i)
    (small : 0x1000 + 4 * image.code.length < 2 ^ 64) :
    CodeAt image pc (image.code.drop i) := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [base, List.length_drop]
    omega
  · rw [base, show (0x1000 + 4 * i - 0x1000) / 4 = i by omega]

theorem init_entry (s : MachineState) {pc : Word} (h : s.pc = pc) :
    SymState.init.toState s pc = s := h ▸ SymState.init_toState s

theorem writeHash_frame_outside (s : MachineState) (digest : BitVec 256) (a dst : Word)
    (hd : s.getReg .x12 = dst) (fits : dst.toNat + 24 < 2 ^ 64)
    (outside : a.toNat < dst.toNat ∨ dst.toNat + 24 < a.toNat) :
    (writeHash s digest).getMem a = s.getMem a := by
  rcases outside with low | high
  · apply writeHash_frame s digest a dst hd
    have ne (k : Word) (hk : k.toNat ≤ 24) : a ≠ dst + k := by
      intro he
      rw [he, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at low
      omega
    exact ⟨ne 24 (by decide), ne 16 (by decide), ne 8 (by decide), by
      intro h
      rw [h] at low
      omega⟩
  · exact writeHash_frame_above s digest a dst hd high

theorem wordDiv_toNat (w : Word) (d : Nat) (hp : 0 < d) (hb : d < 2 ^ 64) :
    (rv64_divu w (BitVec.ofNat 64 d)).toNat = w.toNat / d := by
  have hd : (BitVec.ofNat 64 d).toNat = d := Nat.mod_eq_of_lt hb
  have he : BitVec.ofNat 64 d ≠ 0#64 := ofNat64_ne hb (by decide) (Nat.ne_of_gt hp)
  simp [rv64_divu, he, hd]

theorem wordRem_toNat (w : Word) (d : Nat) (hp : 0 < d) (hb : d < 2 ^ 64) :
    (rv64_remu w (BitVec.ofNat 64 d)).toNat = w.toNat % d := by
  have hd : (BitVec.ofNat 64 d).toNat = d := Nat.mod_eq_of_lt hb
  have he : BitVec.ofNat 64 d ≠ 0#64 := ofNat64_ne hb (by decide) (Nat.ne_of_gt hp)
  simp [rv64_remu, he, hd]

/-- Mask low 63 bits of a 64-bit word (`lo63` of `M = 3 * 2^127` node). -/
theorem word_lo63_and (w : Word) :
    w &&& (0x7fffffffffffffff#64 : Word) = (w.extractLsb' 0 63).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have hmask : (0x7fffffffffffffff#64 : Word).toNat = 2 ^ 63 - 1 := by decide
  change (w &&& (0x7fffffffffffffff#64 : Word)).toNat = (BitVec.setWidth 64 (w.extractLsb' 0 63)).toNat
  rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]

/-- Clear bit 63 via shift-left 1 then logical shift-right 1 (`lo63` of `M = 3 * 2^127` node). -/
theorem word_lo63_shift (w : Word) :
    (w <<< (1 : Nat)) >>> (1 : Nat) = (w.extractLsb' 0 63).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change ((w <<< (1 : Nat)) >>> (1 : Nat)).toNat = (BitVec.setWidth 64 (w.extractLsb' 0 63)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, show (2 : Nat) ^ 64 = 2 ^ 1 * 2 ^ 63 by decide,
    Nat.mod_mul_right_div_self, pow_one, Nat.mul_div_cancel _ (by decide),
    BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero,
    Nat.div_one, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]

/-- Extract bit 63 (carrier bit) of a 64-bit word into bit 0. -/
theorem word_hiBit (w : Word) :
    w >>> (63 : Nat) = (w.extractLsb' 63 1).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (w >>> (63 : Nat)).toNat = (BitVec.setWidth 64 (w.extractLsb' 63 1)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have hlt : w.toNat / 2 ^ 63 < 2 ^ 1 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact w.isLt
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (by decide))]

/-- Pack a 63-bit `lo63` value and a 1-bit carrier bit into bit 63 of a 64-bit word. -/
theorem word_pack_carrier (lo63 : BitVec 63) (bit : BitVec 1) :
    lo63.zeroExtend 64 ||| (bit.zeroExtend 64 <<< (63 : Nat)) = (bit ++ lo63).cast (by decide) := by
  apply BitVec.eq_of_toNat_eq
  have hlo : lo63.zeroExtend 64 = BitVec.ofNat 64 lo63.toNat := (BitVec.ofNat_toNat 64 lo63).symm
  have hbit : bit.zeroExtend 64 = BitVec.ofNat 64 bit.toNat := (BitVec.ofNat_toNat 64 bit).symm
  have hfit : lo63.toNat + bit.toNat * 2 ^ 63 < 2 ^ 64 := by
    have := lo63.isLt
    have := bit.isLt
    omega
  rw [hlo, hbit, word_or_shift _ _ 63 lo63.isLt hfit, BitVec.toNat_cast, BitVec.toNat_append,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit, Nat.shiftLeft_eq,
    Nat.mul_comm bit.toNat, ← Nat.two_pow_add_eq_or_of_lt lo63.isLt, Nat.add_comm]

/-- Masking the second digest word with `0x7fffffffffffffff` recovers `lo63`. -/
theorem digest_lo63_and (d : BitVec 256) :
    d.extractLsb' 64 64 &&& (0x7fffffffffffffff#64 : Word) = (loNode129 d).2.1.zeroExtend 64 := by
  simpa only [loNode129, extract_extract _ 64 0 64 63 (by decide), Nat.add_zero] using
    word_lo63_and (d.extractLsb' 64 64)

/-- Shifting the second digest word left and right by 1 recovers `lo63`. -/
theorem digest_lo63_shift (d : BitVec 256) :
    (d.extractLsb' 64 64 <<< (1 : Nat)) >>> (1 : Nat) = (loNode129 d).2.1.zeroExtend 64 := by
  simpa only [loNode129, extract_extract _ 64 0 64 63 (by decide), Nat.add_zero] using
    word_lo63_shift (d.extractLsb' 64 64)

/-- Computing `((w2 % 3) + (w3 % 3)) % 3` with `remu` recovers the Fermat trit of `loNode129`. -/
theorem digest_trit_remu (d : BitVec 256) :
    rv64_remu (rv64_remu (d.extractLsb' 128 64) 3#64 + rv64_remu (d.extractLsb' 192 64) 3#64) 3#64 =
      topBit64 (loNode129 d).2.2 := by
  apply BitVec.eq_of_toNat_eq
  rw [wordRem_toNat _ 3 (by decide) (by decide), BitVec.toNat_add,
    wordRem_toNat _ 3 (by decide) (by decide), wordRem_toNat _ 3 (by decide) (by decide)]
  have h1 : (d.extractLsb' 128 64).toNat % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : (d.extractLsb' 192 64).toNat % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega : (d.extractLsb' 128 64).toNat % 3 + (d.extractLsb' 192 64).toNat % 3 < 2 ^ 64)]
  exact (topBit64_toNat (loNode129 d).2.2).symm

/-- Conditional subtraction mod 3 on `(w2 % 3) + (w3 % 3)` recovers the Fermat trit of `loNode129`. -/
theorem digest_trit_cond (d : BitVec 256) :
    let s := rv64_remu (d.extractLsb' 128 64) 3#64 + rv64_remu (d.extractLsb' 192 64) 3#64
    (if s.toNat < 3 then s else s - 3#64) = topBit64 (loNode129 d).2.2 := by
  intro s
  apply BitVec.eq_of_toNat_eq
  have hs : s.toNat = (d.extractLsb' 128 64).toNat % 3 + (d.extractLsb' 192 64).toNat % 3 := by
    dsimp only [s]
    rw [BitVec.toNat_add, wordRem_toNat _ 3 (by decide) (by decide),
      wordRem_toNat _ 3 (by decide) (by decide)]
    have h1 : (d.extractLsb' 128 64).toNat % 3 < 3 := Nat.mod_lt _ (by decide)
    have h2 : (d.extractLsb' 192 64).toNat % 3 < 3 := Nat.mod_lt _ (by decide)
    exact Nat.mod_eq_of_lt (by omega)
  rw [topBit64_toNat]
  change _ = ((d.extractLsb' 128 64).toNat % 3 + (d.extractLsb' 192 64).toNat % 3) % 3
  rw [← hs]
  split_ifs with hlt
  · exact (Nat.mod_eq_of_lt hlt).symm
  · have hle : s.toNat ≤ 4 := by
      have h1 : (d.extractLsb' 128 64).toNat % 3 < 3 := Nat.mod_lt _ (by decide)
      have h2 : (d.extractLsb' 192 64).toNat % 3 < 3 := Nat.mod_lt _ (by decide)
      omega
    have hsub : s - 3#64 = BitVec.ofNat 64 (s.toNat - 3) := by
      have hadd : BitVec.ofNat 64 (s.toNat - 3) + 3#64 = s := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (3#64 : Word).toNat = 3 by decide,
          Nat.mod_eq_of_lt (by omega : s.toNat - 3 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : s.toNat - 3 + 3 < 2 ^ 64)]
        omega
      calc s - 3#64 = (BitVec.ofNat 64 (s.toNat - 3) + 3#64) - 3#64 := congrArg (· - 3#64) hadd.symm
        _ = BitVec.ofNat 64 (s.toNat - 3) := add_sub_cancel_right _ _
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s.toNat - 3 < 2 ^ 64)]
    omega

private theorem topSum_lt {k : Nat} (ends : Fin k → Node129) :
    (∑ c : Fin k, (ends c).2.2.val * 4 ^ c.val) < 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    have h1 := ih fun c => ends c.castSucc
    have h2 : (ends (Fin.last k)).2.2.val ≤ 2 := Nat.lt_succ_iff.mp (ends (Fin.last k)).2.2.isLt
    have h3 : (ends (Fin.last k)).2.2.val * 4 ^ k ≤ 2 * 4 ^ k := Nat.mul_le_mul_right _ h2
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- Appending an endpoint to the packed 2-bit-per-trit mask sets the next 2-bit slot. -/
theorem wotsTopMask_snoc {k : Nat} (ends : Fin (k + 1) → Node129) (hk : k < 32) :
    wotsTopMask (fun c : Fin k => ends c.castSucc) |||
        (topBit64 (ends (Fin.last k)).2.2 <<< (2 * k)) = wotsTopMask ends := by
  unfold wotsTopMask topBit64
  have heq : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; rfl
  have hlt : (∑ c : Fin k, (ends c.castSucc).2.2.val * 4 ^ c.val) < 2 ^ (2 * k) := by
    rw [heq]
    exact topSum_lt (fun c : Fin k => ends c.castSucc)
  have hfit : (∑ c : Fin k, (ends c.castSucc).2.2.val * 4 ^ c.val) +
      (ends (Fin.last k)).2.2.val * 2 ^ (2 * k) < 2 ^ 64 := by
    have h := topSum_lt ends
    rw [Fin.sum_univ_castSucc] at h
    have hp : 4 ^ (k + 1) ≤ 2 ^ 64 := by
      calc 4 ^ (k + 1) = 2 ^ (2 * (k + 1)) := by rw [pow_mul]; rfl
        _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [heq]
    simpa only [Fin.val_castSucc, Fin.val_last] using lt_of_lt_of_le h hp
  rw [word_or_shift _ _ (2 * k) hlt hfit, heq, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

/-- Shifting and masking `wotsTopMask` by `3` recovers the `c`-th 2-bit trit. -/
theorem wotsTopMask_at {l : Nat} (hl : l ≤ 22) (ends : Fin l → Node129) (c : Fin l) :
    (wotsTopMask ends >>> (2 * c.val)) &&& 3#64 = topBit64 (ends c).2.2 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (3#64 : Word).toNat = 3 by decide,
    Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (2 * c.val) = 4 ^ c.val by rw [pow_mul]; rfl]
  conv_lhs => rw [show (3 : Nat) = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hmod4 : ((wotsTopMask ends).toNat / 4 ^ c.val) % 4 = (ends c).2.2.val :=
    wotsTopMask_trit hl ends c
  change ((wotsTopMask ends).toNat / 4 ^ c.val) % 4 = _
  rw [hmod4, topBit64_toNat]

/-- Tail extraction beyond the buffer end zero-extends the remaining valid bits (e.g. byte `2935` of `0xbf0`). -/
theorem extractLsb'_tail_zeroExtend {m : Nat} (b : BitVec m) (start len : Nat)
    (_hle : m ≤ start + len) :
    b.extractLsb' start len = (b.extractLsb' start (m - start)).zeroExtend len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (b.extractLsb' start len).getLsbD i =
    (BitVec.setWidth len (b.extractLsb' start (m - start))).getLsbD i
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases hm : i < m - start
  · simp [hi, hm]
  · have hge : m ≤ start + i := by omega
    simp [hi, hm, BitVec.getLsbD_of_ge b _ hge]

/-- Shift-and-mask extraction of an `n`-bit field starting at bit `k` of a 64-bit word. -/
theorem word_extract_mask (w : Word) (k n : Nat) (hn : n ≤ 64) :
    (w >>> k) &&& BitVec.ofNat 64 (2 ^ n - 1) = (w.extractLsb' k n).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have mask : 2 ^ n - 1 < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.pow_le_pow_right (by decide) hn)
  change ((w >>> k) &&& BitVec.ofNat 64 (2 ^ n - 1)).toNat = (BitVec.setWidth 64 (w.extractLsb' k n)).toNat
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt mask, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) hn))]

/-- Logical right-shift by `k ≤ 64` extracts the upper `64 - k` bits. -/
theorem word_extract_shift (w : Word) (k : Nat) (hk : k ≤ 64) :
    w >>> k = (w.extractLsb' k (64 - k)).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (w >>> k).toNat = (BitVec.setWidth 64 (w.extractLsb' k (64 - k))).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
  have b : w.toNat >>> k < 2 ^ (64 - k) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      show 64 - k + k = 64 by omega]
    exact w.isLt
  rw [Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt (lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))]

/-- Reassemble `(a ++ b)` zero-extended into a 64-bit word. -/
theorem word_append_shift {hi lo : Nat} (a : BitVec hi) (b : BitVec lo) (fit : lo + hi ≤ 64) :
    b.zeroExtend 64 ||| (a.zeroExtend 64 <<< lo) = BitVec.ofNat 64 (a ++ b).toNat := by
  have ha : a.zeroExtend 64 = BitVec.ofNat 64 a.toNat := (BitVec.ofNat_toNat 64 a).symm
  have hb : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := (BitVec.ofNat_toNat 64 b).symm
  have hlt := (a ++ b).isLt
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm a.toNat,
    ← Nat.two_pow_add_eq_or_of_lt b.isLt, Nat.add_comm] at hlt
  have hfit : b.toNat + a.toNat * 2 ^ lo < 2 ^ 64 := by
    rw [Nat.mul_comm (2 ^ lo) a.toNat] at hlt
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega : hi + lo ≤ 64))
  rw [ha, hb, word_or_shift _ _ lo b.isLt hfit, BitVec.toNat_append, Nat.shiftLeft_eq,
    Nat.mul_comm a.toNat, ← Nat.two_pow_add_eq_or_of_lt b.isLt, Nat.add_comm]

/-- Reassemble `(a ++ b)` into a full 64-bit word when `lo + hi = 64`. -/
theorem word_append_shift64 {hi lo : Nat} (a : BitVec hi) (b : BitVec lo) (hsum : lo + hi = 64) :
    b.zeroExtend 64 ||| (a.zeroExtend 64 <<< lo) = (a ++ b).cast (by omega) := by
  rw [word_append_shift a b (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_cast,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (a ++ b).isLt (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem readBuffer_sum_lt (s : MachineState) (base n : Nat) :
    (∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i)) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 8 * (n + 1) = 8 * n + 8 by omega, pow_add]
    have hb : (s.getByte (BitVec.ofNat 64 (base + n))).toNat < 2 ^ 8 :=
      (s.getByte (BitVec.ofNat 64 (base + n))).isLt
    change _ + (s.getByte (BitVec.ofNat 64 (base + n))).toNat * 2 ^ (8 * n) < _
    calc
      _ < 2 ^ (8 * n) + (s.getByte (BitVec.ofNat 64 (base + n))).toNat * 2 ^ (8 * n) :=
        Nat.add_lt_add_right ih _
      _ = (1 + (s.getByte (BitVec.ofNat 64 (base + n))).toNat) * 2 ^ (8 * n) := by ring
      _ ≤ 2 ^ 8 * 2 ^ (8 * n) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (8 * n) * 2 ^ 8 := mul_comm _ _

/-- Truncating a longer `readBuffer` to `n ≤ N` bytes equals `readBuffer s base n`. -/
theorem readBuffer_extract_prefix (s : MachineState) (base n N : Nat) (hle : n ≤ N) :
    (readBuffer s base N).extractLsb' 0 (8 * n) = readBuffer s base n := by
  apply BitVec.eq_of_toNat_eq
  unfold readBuffer
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt (readBuffer_sum_lt s base N),
    Nat.mod_eq_of_lt (readBuffer_sum_lt s base n)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Finset.sum_range_add]
  have hhi :
      ∃ q, (∑ x ∈ Finset.range k, (s.getByte (BitVec.ofNat 64 (base + (n + x)))).toNat * 2 ^ (8 * (n + x))) =
        q * 2 ^ (8 * n) := by
    refine ⟨∑ x ∈ Finset.range k, (s.getByte (BitVec.ofNat 64 (base + (n + x)))).toNat * 2 ^ (8 * x), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.mul_assoc, ← pow_add, show 8 * x + 8 * n = 8 * (n + x) by omega]
  obtain ⟨q, hq⟩ := hhi
  rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (readBuffer_sum_lt s base n)]

/-- Reading a byte buffer of length `n ≤ 8 * m` (e.g. `2935 ≤ 2936 = 8 * 367`) as packed words. -/
theorem readBuffer_packWords_prefix (s : MachineState) (base n m : Nat)
    (hle : n ≤ 8 * m) (align : base % 8 = 0) (bound : base + 8 * m ≤ 2 ^ 64) :
    readBuffer s base n =
      (packWords m (fun j => s.getMem (BitVec.ofNat 64 (base + 8 * j)))).extractLsb' 0 (8 * n) := by
  rw [← readBuffer_packWords s base m align bound, readBuffer_extract_prefix s base n (8 * m) hle]

private theorem packBits_sum_lt {k : Nat} (f : Fin k → BitVec 1) :
    (∑ i : Fin k, (f i).toNat * 2 ^ i.val) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, pow_succ, Nat.mul_two]
    have h1 := ih fun i => f i.castSucc
    have h2 : (f (Fin.last k)).toNat ≤ 1 := Nat.lt_succ_iff.mp (f (Fin.last k)).isLt
    have h3 : (f (Fin.last k)).toNat * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ h2
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- Appending the next carrier bit into a packed bitmask word (`tw0`, `tw1`, `tw2Lo`). -/
theorem packBits_snoc {k : Nat} (f : Fin (k + 1) → BitVec 1) (hk : k < 64) :
    (Spec.packBits k (fun i => f i.castSucc)).zeroExtend 64 |||
        ((f (Fin.last k)).zeroExtend 64 <<< k) =
      (Spec.packBits (k + 1) f).zeroExtend 64 := by
  unfold Spec.packBits
  have h1 : (BitVec.ofNat k (∑ i : Fin k, (f i.castSucc).toNat * 2 ^ i.val)).zeroExtend 64 =
      BitVec.ofNat 64 (∑ i : Fin k, (f i.castSucc).toNat * 2 ^ i.val) := by
    have h := (BitVec.ofNat_toNat 64 (BitVec.ofNat k (∑ i : Fin k, (f i.castSucc).toNat * 2 ^ i.val))).symm
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (packBits_sum_lt (fun i => f i.castSucc))] at h
  have h2 : (f (Fin.last k)).zeroExtend 64 = BitVec.ofNat 64 (f (Fin.last k)).toNat :=
    (BitVec.ofNat_toNat 64 (f (Fin.last k))).symm
  have h3 : (BitVec.ofNat (k + 1) (∑ i : Fin (k + 1), (f i).toNat * 2 ^ i.val)).zeroExtend 64 =
      BitVec.ofNat 64 (∑ i : Fin (k + 1), (f i).toNat * 2 ^ i.val) := by
    have h := (BitVec.ofNat_toNat 64 (BitVec.ofNat (k + 1) (∑ i : Fin (k + 1), (f i).toNat * 2 ^ i.val))).symm
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (packBits_sum_lt f)] at h
  have hlt : (∑ i : Fin k, (f i.castSucc).toNat * 2 ^ i.val) < 2 ^ k :=
    packBits_sum_lt (fun i => f i.castSucc)
  have hfit : (∑ i : Fin k, (f i.castSucc).toNat * 2 ^ i.val) +
      (f (Fin.last k)).toNat * 2 ^ k < 2 ^ 64 := by
    have h := packBits_sum_lt f
    rw [Fin.sum_univ_castSucc] at h
    have hp : 2 ^ (k + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    simpa only [Fin.val_castSucc, Fin.val_last] using lt_of_lt_of_le h hp
  rw [h1, h2, h3, word_or_shift _ _ k hlt hfit, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

/-- Bit 63 of slot `nodeIdx`'s second word equals bit `128 * nodeIdx + 127` of the byte buffer. -/
theorem bytes_slot_hiBit {n : Nat} (b : Bytes n) (nodeIdx : Nat) :
    (b.extractLsb' (8 * (16 * nodeIdx + 8)) 64).extractLsb' 63 1 =
      b.extractLsb' (128 * nodeIdx + 127) 1 := by
  rw [extract_extract _ _ _ _ _ (by decide),
    show 8 * (16 * nodeIdx + 8) + 63 = 128 * nodeIdx + 127 by omega]

theorem pow3_40_lt : 3 ^ 40 < 2 ^ 64 := by decide
theorem pow3_20_lt : 3 ^ 20 < 2 ^ 32 := by decide

/-- Advancing a sequential trit-unpacking state by dividing by `3`. -/
theorem trit_step_div (w : Word) (k : Nat) :
    (rv64_divu w 3#64).toNat / 3 ^ k = w.toNat / 3 ^ (k + 1) := by
  rw [wordDiv_toNat w 3 (by decide) (by decide), Nat.div_div_eq_div_mul, ← pow_succ']

/-- Extracting the current trit via `remu w 3#64`. -/
theorem trit_step_rem (w : Word) :
    rv64_remu w 3#64 = BitVec.ofNat 64 (w.toNat % 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [wordRem_toNat w 3 (by decide) (by decide), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

theorem packTritsNat_snoc {k : Nat} (f : Fin (k + 1) → Fin 3) :
    Spec.packTritsNat (k + 1) f =
      Spec.packTritsNat k (fun i => f i.castSucc) + (f (Fin.last k)).val * 3 ^ k := by
  unfold Spec.packTritsNat
  rw [Fin.sum_univ_castSucc]
  rfl

theorem packTritsNat_cons {k : Nat} (f : Fin (k + 1) → Fin 3) :
    Spec.packTritsNat (k + 1) f =
      (f 0).val + 3 * Spec.packTritsNat k (fun i => f i.succ) := by
  unfold Spec.packTritsNat
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, Nat.mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.val_succ, pow_succ']
  ring

end ShrincsGolfCandidate.V3.RvCommon
