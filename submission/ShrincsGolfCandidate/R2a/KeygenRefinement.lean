import ShrincsGolfCandidate.V3.RvCommon
import ShrincsGolfCandidate.R2a.Spec

/-!
R2a keygen refinement. The image is frozen-v3 `r2a_kg.bin` (748 bytes). The
functional target is `R2a.Spec.v3KeygenF`. A 7-block compress has block index 6,
so this file keeps its own trace with bound `q.1 < 7` and does not edit `V3.Trace`.
-/

namespace ShrincsGolfCandidate.R2a.KeygenRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.V3.Rv ShrincsGolfCandidate.V3.RvCommon
open Digits Requests Spec

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-! ### Local trace: hash queries may use 7 blocks -/

inductive KTrace (image : Image) (answer : Tape) :
    Nat → MachineState → Nat → Nat → Nat → Nat → MachineState → Prop where
  | empty (i s) : KTrace image answer i s 0 0 0 0 s
  | ordinary {i s t u k c b q k' c'} (step : Steps image s k' c' t)
      (tail : KTrace image answer i t k c b q u) :
      KTrace image answer i s (k + k') (c' + c) b q u
  | hash {i s u k c b q}
      (fetchEcall : fetch image s = some (.base .ECALL))
      (service : s.getReg .x5 = 0)
      (valid : hashArgumentsValid s = true)
      (bounded : (hashInput s).1 < 7)
      (tail : KTrace image answer (i + 1) (writeHash s (answer i (hashInput s))) k c b q u) :
      KTrace image answer i s (k + 1) (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks + c)
        ((hashInput s).blocks + b) (q + 1) u

theorem KTrace.trans {image : Image} {answer : Tape} {i s t u k c b q k' c' b' q'}
    (first : KTrace image answer i s k c b q t)
    (last : KTrace image answer (i + q) t k' c' b' q' u) :
    KTrace image answer i s (k' + k) (c + c') (b + b') (q + q') u := by
  induction first with
  | empty => simpa using last
  | ordinary step tail ih =>
      simpa only [Nat.add_assoc] using KTrace.ordinary step (ih last)
  | @hash i s t k c b q hf hs hv hb tail ih =>
      have h := KTrace.hash hf hs hv hb (ih (by
        convert last using 1
        omega))
      convert h using 1 <;> omega

def boundedOn {α : Type} (p : OracleComp HashSpec α) (answer : Tape) : Nat → Bool :=
  OracleComp.construct (fun _ _ => true)
    (fun q _ next i => decide (q.1 < 7) && next (answer i q) (i + 1)) p

theorem allQueriesBounded_of_tapes {α : Type} (p : OracleComp HashSpec α)
    (i : Nat) (h : ∀ answer, boundedOn p answer i = true) :
    AllQueriesBounded p := by
  induction p using OracleComp.inductionOn generalizing i with
  | pure a => exact allQueriesBounded_pure a
  | query_bind q f ih =>
      have step (answer : Tape) :
          (decide (q.1 < 7) && boundedOn (f (answer i q)) answer (i + 1)) = true := h answer
      refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp (step fun _ _ => 0)).1, fun a => ?_⟩
      apply ih a (i + 1)
      intro answer
      let splice : Tape := fun n q => if n = i then a else answer n q
      have agree {n : Nat} (hn : i < n) :
          boundedOn (f a) splice n = boundedOn (f a) answer n := by
        induction f a using OracleComp.inductionOn generalizing n with
        | pure x => rfl
        | query_bind q g ih =>
            change (decide (q.1 < 7) && boundedOn (g (splice n q)) splice (n + 1)) =
              (decide (q.1 < 7) && boundedOn (g (answer n q)) answer (n + 1))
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
      change (decide (q.1 < 7) && boundedOn (g (answer i q) >>= _) answer (i + 1)) =
        (decide (q.1 < 7) && boundedOn (g (answer i q)) answer (i + 1))
      rw [ih]

theorem KTrace.boundedOn {image : Image} {answer : Tape} {i s k c b q t}
    (path : KTrace image answer i s k c b q t) (fuel : Nat)
    (last : boundedOn (execute image fuel t) answer (i + q) = true) :
    boundedOn (execute image (fuel + k) s) answer i = true := by
  induction path with
  | empty => exact last
  | ordinary steps tail ih =>
      rw [← Nat.add_assoc, steps.execute, boundedOn_map]
      exact ih last
  | @hash i s t k c b q hf hs hv hb tail ih =>
      rw [← Nat.add_assoc, execute_hash _ hf hs hv]
      change (decide ((hashInput s).1 < 7) &&
        KeygenRefinement.boundedOn (_ <$> execute image _ (writeHash s (answer i (hashInput s))))
          answer (i + 1)) = true
      have index : i + 1 + q = i + (q + 1) := by omega
      rw [boundedOn_map, ih (index ▸ last)]
      simp [hb]

theorem hashCalls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    hashCalls h (f <$> p) = hashCalls h p := by
  rw [map_eq_bind_pure_comp, hashCalls_bind]
  simp [hashCalls_pure]

theorem KTrace.evaluate {image : Image} {h : Hash} {i s k c b q t}
    (path : KTrace image (fun _ => h) i s k c b q t) (fuel : Nat) :
    evalWithAnswerFn h (execute image (fuel + k) s) =
      (evalWithAnswerFn h (execute image fuel t)).charge c b ∧
    hashCalls h (execute image (fuel + k) s) =
      q + hashCalls h (execute image fuel t) := by
  have aux (answer : Tape) {i s k c b q t}
      (path : KTrace image answer i s k c b q t) (ha : answer = fun _ => h) :
      evalWithAnswerFn h (execute image (fuel + k) s) =
        (evalWithAnswerFn h (execute image fuel t)).charge c b ∧
      hashCalls h (execute image (fuel + k) s) =
        q + hashCalls h (execute image fuel t) := by
    induction path with
    | empty => simp
    | ordinary steps tail ih =>
        rw [← Nat.add_assoc, steps.execute, hashCalls_map, evalWithAnswerFn_map', ih.1, ih.2]
        simp
    | @hash i s t k c b q hf hs hv hb tail ih =>
        rw [← Nat.add_assoc, execute_hash _ hf hs hv, evalWithAnswerFn_bind, hashCalls_bind]
        change evalWithAnswerFn h (_ <$> execute image (fuel + k) (writeHash s (h (hashInput s)))) = _ ∧
          1 + hashCalls h (_ <$> execute image (fuel + k) (writeHash s (h (hashInput s)))) = _
        rw [← show answer i (hashInput s) = h (hashInput s) by rw [ha]]
        rw [evalWithAnswerFn_map', hashCalls_map, ih.1, ih.2]
        simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  exact aux _ path rfl

theorem KTrace.ofSteps {image : Image} {answer : Tape} {i : Nat}
    {s t : MachineState} {k c : Nat} (path : Steps image s k c t) :
    KTrace image answer i s k c 0 0 t :=
  by simpa only [Nat.zero_add, Nat.add_zero] using
    KTrace.ordinary path (KTrace.empty (image := image) (answer := answer) i t)

theorem KTrace.costs {image : Image} {answer : Tape} {i : Nat}
    {s t : MachineState} {k c b q k' c' b' q' : Nat}
    (path : KTrace image answer i s k c b q t)
    (hk : k = k') (hc : c = c') (hb : b = b') (hq : q = q') :
    KTrace image answer i s k' c' b' q' t := by
  subst hk hc hb hq
  exact path

theorem KTrace.oneHash {image : Image} {answer : Tape} {i : Nat} {s : MachineState} {q : Query}
    (hf : fetch image s = some (.base .ECALL)) (service : s.getReg .x5 = 0)
    (valid : hashArgumentsValid s = true) (packet : hashInput s = q) (bounded : q.1 < 7) :
    KTrace image answer i s 1 (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks 1
      (writeHash s (answer i q)) := by
  subst q
  exact KTrace.hash hf service valid bounded (.empty _ _)

/-! ### Radix-5 encodings the keygen image computes -/

theorem shiftLow62 (a : Word) :
    (a <<< 2) >>> 2 = BitVec.ofNat 64 (a.toNat % 2 ^ 62) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hsplit : a.toNat = a.toNat % 2 ^ 62 + 2 ^ 62 * (a.toNat / 2 ^ 62) :=
    (Nat.mod_add_div a.toNat (2 ^ 62)).symm
  have hmul : a.toNat * 2 ^ 2 % 2 ^ 64 = (a.toNat % 2 ^ 62) * 4 := by
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul, show 2 ^ 62 * (a.toNat / 2 ^ 62) * 2 ^ 2 = 2 ^ 64 * (a.toNat / 2 ^ 62) by ring,
      Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by have := Nat.mod_lt a.toNat (by decide : 0 < 2 ^ 62); omega)
  rw [hmul, show (2 : Nat) ^ 2 = 4 by decide, Nat.mul_div_cancel _ (by decide),
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

theorem remu5_and3 (a : Word) :
    (rv64_remu a (BitVec.ofNat 64 5) &&& 3) = BitVec.ofNat 64 (a.toNat % 5 % 4) := by
  apply BitVec.eq_of_toNat_eq
  have hr : (rv64_remu a (BitVec.ofNat 64 5)).toNat = a.toNat % 5 :=
    wordRem_toNat a 5 (by decide) (by decide)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, hr, show (3 : Word).toNat = 3 from rfl]
  have hdlt : a.toNat % 5 < 5 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega : a.toNat % 5 % 4 < 2 ^ 64)]
  generalize a.toNat % 5 = d at hdlt ⊢
  interval_cases d <;> decide

theorem remu5_shr2 (a : Word) :
    rv64_remu a (BitVec.ofNat 64 5) >>> 2 = BitVec.ofNat 64 (a.toNat % 5 / 4) := by
  apply BitVec.eq_of_toNat_eq
  have hr : (rv64_remu a (BitVec.ofNat 64 5)).toNat = a.toNat % 5 :=
    wordRem_toNat a 5 (by decide) (by decide)
  rw [BitVec.toNat_ushiftRight, hr, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 2 = 4 by decide]
  have hlt : a.toNat % 5 < 5 := Nat.mod_lt _ (by decide)
  exact (Nat.mod_eq_of_lt (by omega : a.toNat % 5 / 4 < 2 ^ 64)).symm

theorem chainPack (a1 a2 : Word) :
    ((a1 <<< 2) >>> 2) ||| ((rv64_remu a2 (BitVec.ofNat 64 5) &&& 3) <<< 62) =
      BitVec.ofNat 64 (a1.toNat % 2 ^ 62 + 2 ^ 62 * (a2.toNat % 5 % 4)) := by
  rw [shiftLow62, remu5_and3]
  have hlow : a1.toNat % 2 ^ 62 < 2 ^ 62 := Nat.mod_lt _ (by decide)
  have hdig : a2.toNat % 5 % 4 < 4 := Nat.mod_lt _ (by decide)
  have hfit : a1.toNat % 2 ^ 62 + (a2.toNat % 5 % 4) * 2 ^ 62 < 2 ^ 64 := by omega
  rw [word_or_shift (a1.toNat % 2 ^ 62) (a2.toNat % 5 % 4) 62 hlow hfit]
  simp [Nat.mul_comm]

theorem chainTopBit (ans : BitVec 256) :
    rv64_remu (ans.extractLsb' 128 64) (BitVec.ofNat 64 5) >>> 2 =
      topBit64 (loNode129 ans).2.2 := by
  rw [remu5_shr2]
  unfold loNode129 topBit64 digit5
  simp only [BitVec.toNat_ofNat]
  have hlt : (ans.extractLsb' 128 64).toNat % 5 / 4 < 2 := by
    have := Nat.mod_lt (ans.extractLsb' 128 64).toNat (by decide : 0 < 5)
    omega
  rw [Nat.mod_eq_of_lt hlt]

theorem chainHiWord (ans : BitVec 256) :
    ((ans.extractLsb' 64 64 <<< 2) >>> 2) |||
        ((rv64_remu (ans.extractLsb' 128 64) (BitVec.ofNat 64 5) &&& 3) <<< 62) =
      (loNode129 ans).2.1 := by
  rw [chainPack]
  have h62 : (ans.extractLsb' 64 64).toNat % 2 ^ 62 = (ans.extractLsb' 64 62).toNat := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide))]
  unfold loNode129 digit5
  simp only
  rw [h62]

/-- Merkle form: clear the top 3 bits of word 1 and write `a2 % 5` there. -/
theorem merkleHiWord (ans : BitVec 256) :
    ((ans.extractLsb' 64 64 <<< 3) >>> 3) |||
        ((rv64_remu (ans.extractLsb' 128 64) (BitVec.ofNat 64 5)) <<< 61) =
      (loNode ans).2 := by
  have hlow : (ans.extractLsb' 64 64).toNat % 2 ^ 61 = (ans.extractLsb' 64 61).toNat := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide))]
  have hsh : ((ans.extractLsb' 64 64 <<< 3) >>> 3) =
      BitVec.ofNat 64 ((ans.extractLsb' 64 64).toNat % 2 ^ 61) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hsplit : (ans.extractLsb' 64 64).toNat =
        (ans.extractLsb' 64 64).toNat % 2 ^ 61 + 2 ^ 61 * ((ans.extractLsb' 64 64).toNat / 2 ^ 61) :=
      (Nat.mod_add_div _ _).symm
    have hmul : (ans.extractLsb' 64 64).toNat * 2 ^ 3 % 2 ^ 64 =
        ((ans.extractLsb' 64 64).toNat % 2 ^ 61) * 8 := by
      conv_lhs => rw [hsplit]
      rw [Nat.add_mul,
        show 2 ^ 61 * ((ans.extractLsb' 64 64).toNat / 2 ^ 61) * 2 ^ 3 =
          2 ^ 64 * ((ans.extractLsb' 64 64).toNat / 2 ^ 61) by ring,
        Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by
        have hmod := Nat.mod_lt (ans.extractLsb' 64 64).toNat (by decide : 0 < 2 ^ 61)
        omega)
    rw [hmul, show (2 : Nat) ^ 3 = 8 by decide, Nat.mul_div_cancel _ (by decide),
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  have hr : rv64_remu (ans.extractLsb' 128 64) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (digit5 ans) := by
    apply BitVec.eq_of_toNat_eq
    rw [wordRem_toNat _ 5 (by decide) (by decide), BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 5)) (by decide))).symm
  rw [hsh, hr, hlow]
  have hlow61 : (ans.extractLsb' 64 61).toNat < 2 ^ 61 := (ans.extractLsb' 64 61).isLt
  have hdig : digit5 ans < 5 := Nat.mod_lt _ (by decide)
  have hfit : (ans.extractLsb' 64 61).toNat + digit5 ans * 2 ^ 61 < 2 ^ 64 := by omega
  rw [word_or_shift _ _ 61 hlow61 hfit]
  unfold loNode
  simp [Nat.mul_comm]

private theorem maskSum_lt (k : Nat) (ends : Fin k → Node129) :
    (∑ c : Fin k, (ends c).2.2.toNat * 2 ^ c.val) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, pow_succ, Nat.mul_two]
    refine Nat.add_lt_add_of_lt_of_le (ih fun c => ends c.castSucc) ?_
    simpa only [Fin.val_last, Nat.one_mul] using
      Nat.mul_le_mul_right (2 ^ k) (Nat.le_of_lt_succ (ends (Fin.last k)).2.2.isLt)

theorem wotsTopMask_snoc {k : Nat} (ends : Fin (k + 1) → Node129) (hk : k < 64) :
    wotsTopMask (fun c : Fin k => ends c.castSucc) |||
        (topBit64 (ends (Fin.last k)).2.2 <<< k) = wotsTopMask ends := by
  unfold wotsTopMask topBit64
  have hlow := maskSum_lt k (fun c => ends c.castSucc)
  have hbit : (ends (Fin.last k)).2.2.toNat < 2 := (ends (Fin.last k)).2.2.isLt
  have hfit : (∑ c : Fin k, (ends c.castSucc).2.2.toNat * 2 ^ c.val) +
      (ends (Fin.last k)).2.2.toNat * 2 ^ k < 2 ^ 64 := by
    have hs := maskSum_lt (k + 1) ends
    rw [Fin.sum_univ_castSucc] at hs
    exact lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hk))
  rw [word_or_shift _ _ k hlow hfit, Fin.sum_univ_castSucc]
  rfl

theorem hashInput_block7 (s : MachineState) (w0 w1 : Word) (l : Nat) (hl : l ≤ 23)
    (ends : Fin l → Node129)
    (source : s.getReg .x10 = 0x2000) (len : s.getReg .x11 = 448)
    (words : ∀ i : Fin 56, s.getMem (BitVec.ofNat 64 (0x2000 + 8 * i.val)) =
      if h0 : i.val = 0 then w0
      else if h1 : i.val = 1 then w1
      else if h : i.val < 2 + 2 * l then
        let c : Fin l := ⟨(i.val - 2) / 2, by omega⟩
        if (i.val - 2) % 2 = 0 then (ends c).1 else (ends c).2.1
      else if i.val = 48 then wotsTopMask ends
      else 0) :
    hashInput s = qBlock7 l hl w0 w1 ends := by
  rw [hashInput_words s 0x2000 6 source len (by decide) (by decide)]
  unfold qBlock7 packWords
  refine congrArg (fun sum => (⟨6, BitVec.ofNat 3584 sum⟩ : Query)) ?_
  exact Finset.sum_congr rfl fun i _ => congrArg (fun w : Word => w.toNat * 2 ^ (64 * i.val)) (words i)

/-! ### Keygen blocks and leaf loop -/

private abbrev image := V3.Images.keygenImage
private abbrev loaded (sk : SecretKey) := initialState V3.Images.submission .keygen sk
private abbrev layer : Fin 4 := 3

private def kgBases : SymState :=
  { SymState.init with regs := (RegFile.init.set .x10 (.c 0x2000)).set .x12 (.c 0x2200) }

private def pinAns (σ : SymState) : SymState :=
  pin (pin σ .x12 0x2200) .x13 5

private def pinLeaf : SymState :=
  pin (pin (pin SymState.init .x8 0x5000) .x12 0x2200) .x13 5

private def copyEntry : SymState :=
  pin (pin (pin kgBases .x6 0x3800) .x7 0x2010) .x28 46

private def treeEntry : SymState :=
  pin kgBases .x8 0x5000

private def oddEntry : SymState :=
  pin (pin (pin SymState.init .x8 0x5000) .x18 7) .x22 3

private theorem kgBases_entry (s : MachineState) (pc : Word)
    (hp : s.pc = pc) (hsrc : s.getReg .x10 = 0x2000) (hdst : s.getReg .x12 = 0x2200) :
    kgBases.toState s pc = s := by
  let σ : SymState := { SymState.init with regs := SymState.init.regs.set .x10 (.c 0x2000) }
  calc
    kgBases.toState s pc = (σ.toState s pc).setReg .x12 0x2200 :=
      (SymState.toState_setReg σ s pc .x12 (.c 0x2200)).symm
    _ = ((SymState.init.toState s pc).setReg .x10 0x2000).setReg .x12 0x2200 :=
      congrArg (fun t => t.setReg .x12 0x2200)
        (SymState.toState_setReg SymState.init s pc .x10 (.c 0x2000)).symm
    _ = s := by
      simp only [← hp, SymState.init_toState, setReg_eq_self _ _ _ hsrc,
        setReg_eq_self _ _ _ hdst]

shrincs_block setup := pathRun {} image 0x1020 16 0x1000 SymState.init
shrincs_block leafBranch := symRunAux {} (V3.Images.keygenCode.drop 8) 0x1020 1 SymState.init
shrincs_block startLeaf := pathRun {} image 0x1030 8 0x1024 SymState.init
shrincs_block chainBranch := symRunAux {} (V3.Images.keygenCode.drop 12) 0x1030 1 SymState.init
shrincs_block prfRequest := pathRun {} image 0 24 0x1034 kgBases
shrincs_block prfAnswer := pathRun {} image 0x10a4 20 0x1074 (pinAns SymState.init)
shrincs_block stepBranch := symRunAux {} (V3.Images.keygenCode.drop 41) 0x10a4 1 SymState.init
shrincs_block stepRequest := pathRun {} image 0 24 0x10a8 kgBases
shrincs_block stepAnswer := pathRun {} image 0x10a4 20 0x10f0 (pinAns SymState.init)
shrincs_block saveEnd := pathRun {} image 0x1030 16 0x1120 SymState.init
shrincs_block copyInit := pathRun {} image 0x116c 16 0x1148 kgBases
set_option maxHeartbeats 0 in
shrincs_block copyWords := pathRun {} image 0 400 0x116c copyEntry
shrincs_block saveLeaf := pathRun {} image 0x1020 24 0x11b4 pinLeaf
shrincs_block beginTree := pathRun {} image 0x11f4 8 0x1020
  (pin (pin SymState.init .x9 448) .x18 448)
shrincs_block levelTest := pathRun {} image 0x11f8 4 0x11f4 SymState.init
shrincs_block levelBranch := symRunAux {} (V3.Images.keygenCode.drop 126) 0x11f8 1 SymState.init
shrincs_block beginLevel := pathRun {} image 0x1204 6 0x11fc SymState.init
shrincs_block parentBranch := symRunAux {} (V3.Images.keygenCode.drop 129) 0x1204 1 SymState.init
shrincs_block treeRequest := pathRun {noAlias := true} image 0 30 0x1208 treeEntry
shrincs_block treeAnswer := pathRun {} image 0x1204 20 0x1260 pinLeaf
shrincs_block oddTest := pathRun {} image 0x129c 4 0x1298 SymState.init
shrincs_block oddBranch := symRunAux {} (V3.Images.keygenCode.drop 167) 0x129c 1 SymState.init
shrincs_block promoteOdd := pathRun {} image 0x12c4 16 0x12a0 oddEntry
shrincs_block advanceLevel := pathRun {} image 0x11f4 8 0x12c4 SymState.init
-- levelTest already sets the halt service register x5 to 1.
shrincs_block returnRoot := pathRun {} image 0 12 0x12d4 (pin SymState.init .x12 0x2200)

private theorem codeAt_drop (pc : Word) (i : Nat)
    (base : pc.toNat = 0x1000 + 4 * i) (small : i ≤ 187) :
    CodeAt image pc (V3.Images.keygenCode.drop i) := by
  have len : V3.Images.keygenCode.length = 187 := rfl
  change _ ∧ _ ∧ _ ∧ V3.Images.keygenCode.drop i <+: V3.Images.keygenCode.drop _
  rw [base, show (0x1000 + 4 * i - 0x1000) / 4 = i by omega]
  exact ⟨by omega, by omega, by rw [List.length_drop, len]; omega, List.prefix_rfl⟩

private theorem entry (s : MachineState) {pc : Word} (h : s.pc = pc) :
    SymState.init.toState s pc = s := h ▸ SymState.init_toState s

private theorem setup_seed (sk : SecretKey) :
    nodeAt (loaded sk) 0 = skSeedOf sk := by
  unfold nodeAt
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
    MachineState.getMem_setReg]
  change (((initialMachine.writeBytesAsWords _ []).writeBytesAsWords 0 (bytes sk)).getMem 0,
    ((initialMachine.writeBytesAsWords _ []).writeBytesAsWords 0 (bytes sk)).getMem 8) = _
  rw [MachineState.writeBytesAsWords_nil]
  exact Prod.ext (written_value 32 sk 0 0 _ (by decide) (by decide) (by decide))
    (written_value 32 sk 0 8 _ (by decide) (by decide) (by decide))

private theorem setup_path (sk : SecretKey) :
    Steps image (loaded sk) 8 8 (setup.res.toState (loaded sk)) :=
  path_steps setup trivial (entry _ (initialState_pc _ _ _))

/-- The two fixed scratch-buffer registers and radix 5 are live across every leaf. -/
private structure Bases (s : MachineState) : Prop where
  src : s.getReg .x10 = 0x2000
  dst : s.getReg .x12 = 0x2200
  five : s.getReg .x13 = 5

private def regNode (s : MachineState) (lo hi : Reg) : Node :=
  (s.getReg lo, s.getReg hi)

private theorem prf_header (leaf chain : Nat) (hl : leaf < 448) (hp : chain < 23) :
    (0x305 : Word) ||| (BitVec.ofNat 64 leaf <<< 12) ||| (BitVec.ofNat 64 chain <<< 24) =
      w0PrfWots 3 leaf chain := by
  change (BitVec.ofNat 64 0x305 ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0PrfWots
  rw [Nat.mod_eq_of_lt (by omega : leaf < 4096), Nat.mod_eq_of_lt (by omega : chain < 256)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]

private theorem chain_header (leaf chain step : Nat)
    (hl : leaf < 448) (hc : chain < 23) (hs : step < 37) :
    (0x318 : Word) ||| (BitVec.ofNat 64 leaf <<< 12) |||
        (BitVec.ofNat 64 chain <<< 24) ||| (BitVec.ofNat 64 step <<< 32) =
      w0WotsStep 3 leaf chain step := by
  change ((BitVec.ofNat 64 0x318 ||| _) ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
    word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0WotsStep
  rw [Nat.mod_eq_of_lt (by omega : leaf < 4096), Nat.mod_eq_of_lt (by omega : chain < 256),
    Nat.mod_eq_of_lt (by omega : step < 256)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]

private def endpointBase (c : Nat) : Word := BitVec.ofNat 64 (0x3800 + 16 * c)
private def treeBase (j : Nat) : Word := BitVec.ofNat 64 (0x5000 + 16 * j)

private def writeNode (s : MachineState) (dst : Word) (node : Node) (a : Word) : Word :=
  if a = dst + 8 then node.2 else if a = dst then node.1 else s.getMem a

private theorem slot_addr (base j : Nat) :
    (BitVec.ofNat 64 j <<< 4) + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 16 * j) := by
  rw [wordShl, ofNat64_add]
  congr 1
  omega

private theorem slot_valid (base j : Nat) (align : base % 8 = 0)
    (bound : base + 16 * j + 16 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 (base + 16 * j)) 8 = true ∧
    accessValid (BitVec.ofNat 64 (base + 16 * j) + 8) 8 = true := by
  constructor
  · exact validDword _ (by omega) (by omega)
  · change accessValid (BitVec.ofNat 64 (base + 16 * j) + BitVec.ofNat 64 8) 8 = _
    rw [ofNat64_add]
    exact validDword _ (by omega) (by omega)

private theorem smallWord (n : Nat) (h : n < MEMORY_BYTES) : (BitVec.ofNat 64 n).toNat = n :=
  Nat.mod_eq_of_lt (lt_trans h (by decide))

private theorem slot_toNat (base i : Nat) (hi : Bool)
    (bound : base + 16 * i + 8 < MEMORY_BYTES) :
    (BitVec.ofNat 64 (base + 16 * i) + (if hi then 8 else 0)).toNat =
      base + 16 * i + (if hi then 8 else 0) := by
  cases hi
  · rw [show (if false then (8 : Word) else 0) = BitVec.ofNat 64 0 from rfl, ofNat64_add]
    exact smallWord _ (by omega)
  · rw [show (if true then (8 : Word) else 0) = BitVec.ofNat 64 8 from rfl, ofNat64_add]
    exact smallWord _ bound

private theorem slot_low (base i : Nat) (bound : base + 16 * i + 8 < MEMORY_BYTES) :
    (BitVec.ofNat 64 (base + 16 * i)).toNat = base + 16 * i :=
  smallWord _ (by omega)

private theorem slot_high (base i : Nat) (bound : base + 16 * i + 8 < MEMORY_BYTES) :
    (BitVec.ofNat 64 (base + 16 * i) + 8).toNat = base + 16 * i + 8 :=
  slot_toNat base i true bound

private theorem writeNode_outside (s : MachineState) (a dst : Word) (node : Node)
    (low : a.toNat < dst.toNat ∨ dst.toNat + 8 < a.toNat)
    (fits : dst.toNat + 8 < 2 ^ 64) :
    writeNode s dst node a = s.getMem a := by
  have hd : (dst + 8).toNat = dst.toNat + 8 := by
    change (dst + BitVec.ofNat 64 8).toNat = _
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 8).toNat = 8 from rfl, Nat.mod_eq_of_lt fits]
  unfold writeNode
  rw [if_neg, if_neg]
  · intro h
    rw [h] at low
    omega
  · intro h
    rw [h, hd] at low
    omega

private def arrayNode (s : MachineState) (base i : Nat) : Node :=
  nodeAt s (BitVec.ofNat 64 (base + 16 * i))

private theorem arrayNode_store {s t : MachineState} {base i j : Nat} {n : Node}
    (hi : base + 16 * i + 8 < MEMORY_BYTES) (hj : base + 16 * j + 8 < MEMORY_BYTES)
    (lo : t.getMem (BitVec.ofNat 64 (base + 16 * j)) =
      writeNode s (BitVec.ofNat 64 (base + 16 * i)) n (BitVec.ofNat 64 (base + 16 * j)))
    (high : t.getMem (BitVec.ofNat 64 (base + 16 * j) + 8) =
      writeNode s (BitVec.ofNat 64 (base + 16 * i)) n (BitVec.ofNat 64 (base + 16 * j) + 8)) :
    arrayNode t base j = if j = i then n else arrayNode s base j := by
  have il := slot_low base i hi
  have ih := slot_high base i hi
  have jl := slot_low base j hj
  have jh := slot_high base j hj
  by_cases same : j = i
  · subst j
    rw [if_pos rfl]
    apply Prod.ext
    · change t.getMem _ = n.1
      rw [lo]
      simp [writeNode]
    · change t.getMem (_ + 8) = n.2
      rw [high]
      exact if_pos rfl
  · rw [if_neg same]
    have fits : (BitVec.ofNat 64 (base + 16 * i)).toNat + 8 < 2 ^ 64 := by
      rw [il]
      exact lt_trans hi (by decide)
    apply Prod.ext
    · change t.getMem _ = s.getMem _
      rw [lo, writeNode_outside _ _ _ _ (by rw [jl, il]; omega) fits]
    · change t.getMem (_ + 8) = s.getMem (_ + 8)
      rw [high, writeNode_outside _ _ _ _ (by rw [jh, il]; omega) fits]

private theorem tree_bound (j : Nat) (hj : j < 448) : 0x5000 + 16 * j + 8 < MEMORY_BYTES := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  omega

private theorem tree_low (j : Nat) (hj : j < 448) : 0x5000 ≤ (treeBase j).toNat := by
  rw [treeBase, slot_low _ _ (tree_bound j hj)]
  omega

private theorem tree_high (j : Nat) (hj : j < 448) : 0x5000 ≤ (treeBase j + 8).toNat := by
  rw [treeBase, slot_high _ _ (tree_bound j hj)]
  omega

private structure LeafRegs (s : MachineState) (leaf : Nat) (seed : Node) : Prop where
  bases : Bases s
  leafReg : s.getReg .x9 = BitVec.ofNat 64 leaf
  leafLimit : s.getReg .x18 = 448
  treeBase : s.getReg .x8 = 0x5000
  seedRegs : regNode s .x20 .x21 = seed

private structure ChainRegs (s : MachineState) (leaf ch : Nat) (seed : Node) (mask : Word) : Prop where
  leaf : LeafRegs s leaf seed
  chain : s.getReg .x22 = BitVec.ofNat 64 ch
  chainLimit : s.getReg .x23 = 23
  maskReg : s.getReg .x24 = mask

private structure ChainHead (s : MachineState) (leaf ch : Nat) (seed : Node) (mask : Word) : Prop where
  pc : s.pc = 0x1030
  regs : ChainRegs s leaf ch seed mask

private def stepNode (s : MachineState) (node : Node129) : Prop :=
  s.getReg .x25 = node.1 ∧ s.getReg .x26 = node.2.1 ∧ s.getReg .x27 = topBit64 node.2.2

private structure StepHead (s : MachineState) (leaf ch step : Nat) (seed : Node)
    (mask : Word) (node : Node129) : Prop where
  pc : s.pc = 0x10a4
  regs : ChainRegs s leaf ch seed mask
  stepReg : s.getReg .x28 = BitVec.ofNat 64 step
  limit : s.getReg .x29 = 37
  data : stepNode s node

private theorem prf_run (answer : Tape) (i : Nat) {s : MachineState} {leaf ch : Nat}
    {seed : Node} {mask : Word} (head : ChainHead s leaf ch seed mask)
    (hl : leaf < 448) (hc : ch < 23) :
    ∃ t, KTrace image answer i s 29 161 1 1 t ∧
      StepHead t leaf ch 0 seed mask (loNode129 (answer i (reqPrfWots 3 leaf ch 0 seed))) ∧
      ∀ a : Word, 0x3800 ≤ a.toNat → t.getMem a = s.getMem a := by
  let b := chainBranch.res.toState s
  let call := prfRequest.res.toState b
  let q := reqPrfWots 3 leaf ch 0 seed
  let after := writeHash call (answer i q)
  let t := prfAnswer.res.toState after
  have branch : Steps image s 1 1 b :=
    block_steps chainBranch (codeAt_drop 0x1030 12 rfl (by decide)) trivial (entry _ head.pc)
  have go : b.pc = 0x1034 := by
    change (if !BitVec.ult (s.getReg .x22) (s.getReg .x23) then (0x1148 : Word) else 0x1034) = _
    rw [head.regs.chain, head.regs.chainLimit]
    change (if !BitVec.ult (BitVec.ofNat 64 ch) (BitVec.ofNat 64 23) then (0x1148 : Word) else 0x1034) = _
    rw [wordUlt (lt_trans hc (by decide)) (by decide)]
    simp [hc]
  have pre : Steps image b 15 15 call := path_steps prfRequest trivial
    (kgBases_entry b _ go head.regs.leaf.bases.src head.regs.leaf.bases.dst)
  have packet : hashInput call = q := by
    rw [hashInput_block1 call rfl rfl]
    change qBlock1 ((0x305 : Word) ||| (s.getReg .x9 <<< 12) ||| (s.getReg .x22 <<< 24))
      0 (s.getReg .x20) (s.getReg .x21) 0 0 0 0 = _
    rw [head.regs.leaf.leafReg, head.regs.chain, prf_header _ _ hl hc,
      show s.getReg .x20 = seed.1 from congrArg Prod.fst head.regs.leaf.seedRegs,
      show s.getReg .x21 = seed.2 from congrArg Prod.snd head.regs.leaf.seedRegs]
    rfl
  have hashCall : KTrace image answer i call 1 130 1 1 after :=
    KTrace.oneHash (path_ecall prfRequest trivial rfl) rfl
      (hashArguments_fixed call rfl rfl rfl) packet (by change 0 < 7; decide)
  have post : Steps image after 12 15 t := path_steps prfAnswer trivial
    (pin_entry (pin_entry (entry _ rfl) rfl) head.regs.leaf.bases.five)
  refine ⟨t, KTrace.ordinary (branch.trans pre) (hashCall.trans (.ofSteps post)),
    ⟨rfl, ⟨⟨⟨rfl, rfl, rfl⟩, head.regs.leaf.leafReg, head.regs.leaf.leafLimit,
      head.regs.leaf.treeBase, head.regs.leaf.seedRegs⟩, head.regs.chain,
      head.regs.chainLimit, head.regs.maskReg⟩, rfl, rfl, ?_⟩, ?_⟩
  · have hw (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
    change after.getMem 0x2200 = _ ∧
      ((after.getMem 0x2208 <<< 2) >>> 2) |||
        ((rv64_remu (after.getMem 0x2210) (BitVec.ofNat 64 5) &&& 3) <<< 62) = _ ∧
      rv64_remu (after.getMem 0x2210) (BitVec.ofNat 64 5) >>> 2 = _
    rw [hw, hw, hw]
    exact ⟨rfl, chainHiWord _, chainTopBit _⟩
  · intro a ha
    change after.getMem a = s.getMem a
    rw [writeHash_frame_above call (answer i q) a 0x2200 rfl (by change 0x2218 < a.toNat; omega)]
    exact result_frame_const_above prfRequest.res b 0x3800 a ha (by decide)

private theorem chain_step (answer : Tape) (i : Nat) {s : MachineState} {leaf ch step : Nat}
    {seed : Node} {mask : Word} {node : Node129} (head : StepHead s leaf ch step seed mask node)
    (hl : leaf < 448) (hc : ch < 23) (hs : step < 37) :
    ∃ t, KTrace image answer i s 31 163 1 1 t ∧
      StepHead t leaf ch (step + 1) seed mask
        (loNode129 (answer i (reqWotsStep 3 leaf ch step 0 node))) ∧
      ∀ a : Word, 0x3800 ≤ a.toNat → t.getMem a = s.getMem a := by
  let b := stepBranch.res.toState s
  let call := stepRequest.res.toState b
  let q := reqWotsStep 3 leaf ch step 0 node
  let after := writeHash call (answer i q)
  let t := stepAnswer.res.toState after
  have branch : Steps image s 1 1 b :=
    block_steps stepBranch (codeAt_drop 0x10a4 41 rfl (by decide)) trivial (entry _ head.pc)
  have go : b.pc = 0x10a8 := by
    change (if !BitVec.ult (s.getReg .x28) (s.getReg .x29) then (0x1120 : Word) else 0x10a8) = _
    rw [head.stepReg, head.limit]
    change (if !BitVec.ult (BitVec.ofNat 64 step) (BitVec.ofNat 64 37) then (0x1120 : Word) else 0x10a8) = _
    rw [wordUlt (lt_trans hs (by decide)) (by decide)]
    simp [hs]
  have pre : Steps image b 17 17 call := path_steps stepRequest trivial
    (kgBases_entry b _ go head.regs.leaf.bases.src head.regs.leaf.bases.dst)
  have packet : hashInput call = q := by
    rw [hashInput_block1 call rfl rfl]
    change qBlock1 ((0x318 : Word) ||| (s.getReg .x9 <<< 12) ||| (s.getReg .x22 <<< 24) |||
      (s.getReg .x28 <<< 32)) 0 (s.getReg .x25) (s.getReg .x26) 0 0 (s.getReg .x27) 0 = _
    rw [head.regs.leaf.leafReg, head.regs.chain, head.stepReg, chain_header _ _ _ hl hc hs,
      head.data.1, head.data.2.1, head.data.2.2]
    rfl
  have hashCall : KTrace image answer i call 1 130 1 1 after :=
    KTrace.oneHash (path_ecall stepRequest trivial rfl) rfl
      (hashArguments_fixed call rfl rfl rfl) packet (by change 0 < 7; decide)
  have post : Steps image after 12 15 t := path_steps stepAnswer trivial
    (pin_entry (pin_entry (entry _ rfl) rfl) head.regs.leaf.bases.five)
  refine ⟨t, KTrace.ordinary (branch.trans pre) (hashCall.trans (.ofSteps post)),
    ⟨rfl, ⟨⟨⟨rfl, rfl, rfl⟩, head.regs.leaf.leafReg, head.regs.leaf.leafLimit,
      head.regs.leaf.treeBase, head.regs.leaf.seedRegs⟩, head.regs.chain,
      head.regs.chainLimit, head.regs.maskReg⟩, ?_, head.limit, ?_⟩, ?_⟩
  · change s.getReg .x28 + BitVec.ofNat 64 1 = _
    rw [head.stepReg, ofNat64_add]
  · have hw (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
    change after.getMem 0x2200 = _ ∧
      ((after.getMem 0x2208 <<< 2) >>> 2) |||
        ((rv64_remu (after.getMem 0x2210) (BitVec.ofNat 64 5) &&& 3) <<< 62) = _ ∧
      rv64_remu (after.getMem 0x2210) (BitVec.ofNat 64 5) >>> 2 = _
    rw [hw, hw, hw]
    exact ⟨rfl, chainHiWord _, chainTopBit _⟩
  · intro a ha
    change after.getMem a = s.getMem a
    rw [writeHash_frame_above call (answer i q) a 0x2200 rfl (by change 0x2218 < a.toNat; omega)]
    exact result_frame_const_above stepRequest.res b 0x3800 a ha (by decide)

private def chainOn (answer : Tape) (leaf chain : Nat) :
    (n i step : Nat) → Node129 → Node129
  | 0, _, _, node => node
  | n + 1, i, step, node =>
    chainOn answer leaf chain n (i + 1) (step + 1)
      (loNode129 (answer i (reqWotsStep 3 leaf chain step 0 node)))

private theorem chainOn_const (h : Hash) (leaf chain n i step : Nat) (node : Node129) :
    chainOn (fun _ => h) leaf chain n i step node =
      wotsChainF h layer leaf chain 0 node step n := by
  induction n generalizing i step node with
  | zero => rfl
  | succ n ih =>
    rw [chainOn, ih, wotsChainF]
    rfl

private theorem chain_loop (answer : Tape) (leaf chain : Nat) (hl : leaf < 448)
    (hc : chain < 23) (n i step : Nat) (limit : step + n = 37)
    (s : MachineState) (seed : Node) (mask : Word) (node : Node129)
    (head : StepHead s leaf chain step seed mask node) :
    ∃ t, KTrace image answer i s (31 * n) (163 * n) n n t ∧
      StepHead t leaf chain 37 seed mask (chainOn answer leaf chain n i step node) ∧
      ∀ a : Word, 0x3800 ≤ a.toNat → t.getMem a = s.getMem a := by
  induction n generalizing i step s node with
  | zero =>
    have h : step = 37 := by omega
    subst step
    exact ⟨s, .empty _ _, head, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨mid, stepTrace, next, frame⟩ := chain_step answer i head hl hc (by omega)
    obtain ⟨t, rest, done, keep⟩ := ih (i + 1) (step + 1) (by omega) mid _ next
    exact ⟨t, (stepTrace.trans rest).costs (by omega) (by omega) (by omega) (by omega),
      done, fun a ha => (keep a ha).trans (frame a ha)⟩

private def endsOn (answer : Tape) (i leaf : Nat) (seed : Node) (c : Nat) : Node129 :=
  let j := i + 38 * c
  chainOn answer leaf c 37 (j + 1) 0 (loNode129 (answer j (reqPrfWots 3 leaf c 0 seed)))

private def maskOn (answer : Tape) (i leaf : Nat) (seed : Node) (n : Nat) : Word :=
  wotsTopMask (fun c : Fin n => endsOn answer i leaf seed c.val)

private theorem chain_save (answer : Tape) (i : Nat) {s : MachineState} {leaf c : Nat}
    {seed : Node} (head : ChainHead s leaf c seed (maskOn answer i leaf seed c))
    (hl : leaf < 448) (hc : c < 23) :
    ∃ t, KTrace image answer (i + 38 * c) s 1187 6203 38 38 t ∧
      ChainHead t leaf (c + 1) seed (maskOn answer i leaf seed (c + 1)) ∧
      (∀ j < 23, arrayNode t 0x3800 j =
        if j = c then node129To128 (endsOn answer i leaf seed c) else arrayNode s 0x3800 j) ∧
      ∀ a : Word, 0x5000 ≤ a.toNat → t.getMem a = s.getMem a := by
  let j := i + 38 * c
  let n := endsOn answer i leaf seed c
  obtain ⟨beg, prf, start, keep₁⟩ := prf_run answer j head hl hc
  obtain ⟨done, steps, finish, keep₂⟩ := chain_loop answer leaf c hl hc 37 (j + 1) 0 rfl beg _ _ _ start
  let b := stepBranch.res.toState done
  let t := saveEnd.res.toState b
  have br : Steps image done 1 1 b :=
    block_steps stepBranch (codeAt_drop 0x10a4 41 rfl (by decide)) trivial (entry _ finish.pc)
  have go : b.pc = 0x1120 := by
    change (if !BitVec.ult (done.getReg .x28) (done.getReg .x29) then (0x1120 : Word) else 0x10a8) = _
    rw [finish.stepReg, finish.limit]
    rfl
  have reg : b.getReg .x22 = BitVec.ofNat 64 c := finish.regs.chain
  have lo : (b.getReg .x22 <<< 4) + 0x3800 = endpointBase c := by rw [reg]; exact slot_addr _ _
  have hi : (b.getReg .x22 <<< 4) + 0x3808 = endpointBase c + 8 := by
    rw [← lo, BitVec.add_assoc]
    rfl
  have bound (x : Nat) (hx : x < 23) : 0x3800 + 16 * x + 16 ≤ MEMORY_BYTES := by
    have sz : MEMORY_BYTES = 16777216 := rfl
    omega
  have valid : saveEnd.res.obligs b := by
    change accessValid ((b.getReg .x22 <<< 4) + 0x3808) 8 = true ∧
      accessValid ((b.getReg .x22 <<< 4) + 0x3800) 8 = true
    rw [lo, hi]
    exact And.comm.mp (slot_valid _ _ (by decide) (bound c hc))
  have store : Steps image b 10 10 t := path_steps saveEnd valid (entry _ go)
  have data : stepNode b n := finish.data
  have write (a : Word) (ha : 0x3800 ≤ a.toNat) :
      t.getMem a = writeNode s (endpointBase c) (node129To128 n) a := by
    change (if a = (b.getReg .x22 <<< 4) + 0x3808 then b.getReg .x26
      else if a = (b.getReg .x22 <<< 4) + 0x3800 then b.getReg .x25 else b.getMem a) = _
    rw [lo, hi, data.1, data.2.1, show b.getMem a = s.getMem a from (keep₂ a ha).trans (keep₁ a ha)]
    rfl
  refine ⟨t, (prf.trans (steps.trans (.ofSteps (br.trans store)))).costs
    (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_⟩
  · refine ⟨rfl, ⟨⟨finish.regs.leaf.bases.src, finish.regs.leaf.bases.dst, finish.regs.leaf.bases.five⟩,
      finish.regs.leaf.leafReg, finish.regs.leaf.leafLimit,
      finish.regs.leaf.treeBase, finish.regs.leaf.seedRegs⟩, ?_, finish.regs.chainLimit, ?_⟩
    · change b.getReg .x22 + BitVec.ofNat 64 1 = _
      rw [reg, ofNat64_add]
    · change b.getReg .x24 ||| BinOp.eval .sll (b.getReg .x27) (b.getReg .x22) = _
      simp only [BinOp.eval]
      rw [show b.getReg .x24 = _ from finish.regs.maskReg, data.2.2, reg, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_trans hc (by decide)), Nat.mod_eq_of_lt (by omega : c < 64)]
      exact wotsTopMask_snoc (fun k : Fin (c + 1) => endsOn answer i leaf seed k.val) (by omega)
  · intro k hk
    have h₁ : 0x3800 + 16 * c + 8 < MEMORY_BYTES := by have := bound c hc; omega
    have h₂ : 0x3800 + 16 * k + 8 < MEMORY_BYTES := by have := bound k hk; omega
    exact arrayNode_store h₁ h₂ (write _ (by rw [slot_low _ _ h₂]; omega))
      (write _ (by rw [slot_high _ _ h₂]; omega))
  · intro a ha
    rw [write a (by omega)]
    have hb : (endpointBase c).toNat = 0x3800 + 16 * c := smallWord _ (by have := bound c hc; omega)
    apply writeNode_outside
    · rw [hb]
      omega
    · rw [hb]
      exact lt_trans (show 0x3800 + 16 * c + 8 < MEMORY_BYTES by have := bound c hc; omega) (by decide)

private theorem chain_batch (answer : Tape) (i leaf : Nat) (seed : Node) (hl : leaf < 448)
    (s : MachineState) (start : ChainHead s leaf 0 seed (maskOn answer i leaf seed 0))
    (c : Nat) (hc : c ≤ 23) :
    ∃ t, KTrace image answer i s (1187 * c) (6203 * c) (38 * c) (38 * c) t ∧
      ChainHead t leaf c seed (maskOn answer i leaf seed c) ∧
      (∀ j < 23, arrayNode t 0x3800 j = if j < c then node129To128 (endsOn answer i leaf seed j)
        else arrayNode s 0x3800 j) ∧
      ∀ a : Word, 0x5000 ≤ a.toNat → t.getMem a = s.getMem a := by
  induction c with
  | zero => exact ⟨s, .empty _ _, start, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ c ih =>
    obtain ⟨m, prev, head, table, keep⟩ := ih (by omega)
    obtain ⟨t, next, done, update, frame⟩ := chain_save answer i head hl (by omega)
    refine ⟨t, (prev.trans next).costs (by omega) (by omega) (by omega) (by omega), done, ?_,
      fun a ha => (frame a ha).trans (keep a ha)⟩
    intro j hj
    rw [update j hj]
    by_cases h : j = c
    · subst j
      rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg h, table j hj]
      have eq : j < c ↔ j < c + 1 := by omega
      simp only [eq]

private def leafOn (answer : Tape) (i leaf : Nat) (seed : Node) : Node :=
  loNode (answer (i + 874) (reqWotsCompress 23 (by decide) 3 leaf 0
    (fun c => endsOn answer i leaf seed c.val)))

private theorem leafOn_const (h : Hash) (i leaf : Nat) (seed : Node) :
    leafOn (fun _ => h) i leaf seed = wotsLeafRootF h seed layer 0 leaf := by
  have eqEnds : (fun c : Fin 23 => endsOn (fun _ => h) i leaf seed c.val) =
      (fun c : Fin 23 => wotsChainF h layer leaf c.val 0 (wotsSkF h seed layer 0 leaf c.val) 0 37) :=
    funext (fun c => chainOn_const h leaf c.val 37 (i + 38 * c.val + 1) 0
      (loNode129 (h (reqPrfWots 3 leaf c.val 0 seed))))
  unfold leafOn
  rw [eqEnds]
  rfl

private theorem compress_header (leaf : Nat) (hl : leaf < 448) :
    (0x31c : Word) ||| (BitVec.ofNat 64 leaf <<< 12) = w0WotsCompress 3 leaf := by
  change BitVec.ofNat 64 0x31c ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega)]
  unfold w0WotsCompress
  rw [Nat.mod_eq_of_lt (by omega : leaf < 4096)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]

private theorem copy_steps (s : MachineState) (pc : s.pc = 0x1148) (base : Bases s) :
    Steps image s 342 342 (copyWords.res.toState (copyInit.res.toState s)) := by
  let m := copyInit.res.toState s
  have start : Steps image s 9 9 m :=
    path_steps copyInit trivial (kgBases_entry _ _ pc base.src base.dst)
  have he : copyEntry.toState m 0x116c = m :=
    pin_entry (pin_entry (pin_entry (kgBases_entry m _ rfl rfl rfl) rfl) rfl) rfl
  have rest : Steps image m 333 333 (copyWords.res.toState m) := path_steps copyWords trivial he
  exact start.trans rest

set_option maxHeartbeats 800000 in
private theorem copy_packet (s : MachineState) (leaf : Nat) (hl : leaf < 448)
    (hreg : s.getReg .x9 = BitVec.ofNat 64 leaf) (ends : Fin 23 → Node129)
    (data : ∀ c : Fin 23, arrayNode s 0x3800 c.val = node129To128 (ends c))
    (mask : s.getReg .x24 = wotsTopMask ends) :
    hashInput (copyWords.res.toState (copyInit.res.toState s)) =
      reqWotsCompress 23 (by decide) 3 leaf 0 ends := by
  let t := copyWords.res.toState (copyInit.res.toState s)
  unfold reqWotsCompress
  rw [dif_neg (by decide)]
  apply hashInput_block7 t (w0WotsCompress 3 leaf) 0 23 (by decide) ends rfl rfl
  intro i
  have word0 : t.getMem 0x2000 = w0WotsCompress 3 leaf := by
    change (0x31c : Word) ||| (s.getReg .x9 <<< 12) = _
    rw [hreg, compress_header _ hl]
  have copied (j : Fin 46) : t.getMem (BitVec.ofNat 64 (0x2010 + 8 * j.val)) =
      if j.val % 2 = 0 then (arrayNode s 0x3800 (j.val / 2)).1
      else (arrayNode s 0x3800 (j.val / 2)).2 := by
    fin_cases j <;> rfl
  split
  · rename_i h
    rw [h]
    exact word0
  split
  · rename_i h
    rw [h]
    rfl
  split
  · rename_i h₀ h₁ h
    let j : Fin 46 := ⟨i.val - 2, by omega⟩
    have addr : 0x2000 + 8 * i.val = 0x2010 + 8 * j.val := by dsimp [j]; omega
    rw [addr, copied]
    let c : Fin 23 := ⟨j.val / 2, by have := j.isLt; omega⟩
    have lo : (arrayNode s 0x3800 (j.val / 2)).1 = (ends c).1 := congrArg Prod.fst (data c)
    have hi : (arrayNode s 0x3800 (j.val / 2)).2 = (ends c).2.1 := congrArg Prod.snd (data c)
    change (if j.val % 2 = 0 then _ else _) = (if j.val % 2 = 0 then (ends c).1 else (ends c).2.1)
    rw [lo, hi]
  · rename_i _ _ h
    split
    · rename_i hi
      rw [hi]
      exact mask
    · rename_i hi
      have htail : i.val = 49 ∨ i.val = 50 ∨ i.val = 51 ∨ i.val = 52 ∨
          i.val = 53 ∨ i.val = 54 ∨ i.val = 55 := by omega
      rcases htail with h49 | h50 | h51 | h52 | h53 | h54 | h55
      · rw [h49]; rfl
      · rw [h50]; rfl
      · rw [h51]; rfl
      · rw [h52]; rfl
      · rw [h53]; rfl
      · rw [h54]; rfl
      · rw [h55]; rfl

private theorem copy_treeFrame (s : MachineState) (a : Word) (ha : 0x5000 ≤ a.toNat) :
    (copyWords.res.toState (copyInit.res.toState s)).getMem a = s.getMem a :=
  (result_frame_const_above _ _ 0x5000 a ha (by decide)).trans
    (result_frame_const_above _ _ 0x5000 a ha (by decide))

private theorem saveLeaf_obligs (s : MachineState) (leaf : Nat) (hl : leaf < 448)
    (reg : s.getReg .x9 = BitVec.ofNat 64 leaf) :
    saveLeaf.res.obligs s := by
  have h₀ : (s.getReg .x9 <<< 4) + 0x5000 = treeBase leaf := by
    rw [reg]
    exact slot_addr _ _
  have h₁ : (s.getReg .x9 <<< 4) + 0x5008 = treeBase leaf + 8 := by
    rw [← h₀, BitVec.add_assoc]
    rfl
  have ok := slot_valid 0x5000 leaf (by decide)
    (by have sz : MEMORY_BYTES = 16777216 := rfl; omega)
  change accessValid ((s.getReg .x9 <<< 4) + 0x5008) 8 = true ∧
      accessValid ((s.getReg .x9 <<< 4) + 0x5000) 8 = true
  rw [h₀, h₁]
  exact ⟨ok.2, ok.1⟩

private theorem saveLeaf_write (s : MachineState) (leaf : Nat) (a : Word)
    (reg : s.getReg .x9 = BitVec.ofNat 64 leaf) :
    (saveLeaf.res.toState s).getMem a =
      writeNode s (treeBase leaf)
        (s.getMem 0x2200,
          ((s.getMem 0x2208 <<< 3) >>> 3) |||
            (rv64_remu (s.getMem 0x2210) (BitVec.ofNat 64 5) <<< 61)) a := by
  have h₀ : (s.getReg .x9 <<< 4) + 0x5000 = treeBase leaf := by
    rw [reg]
    exact slot_addr _ _
  have h₁ : (s.getReg .x9 <<< 4) + 0x5008 = treeBase leaf + 8 := by
    rw [← h₀, BitVec.add_assoc]
    rfl
  change (if a = (s.getReg .x9 <<< 4) + 0x5008 then
      ((s.getMem 0x2208 <<< 3) >>> 3) |||
        (rv64_remu (s.getMem 0x2210) (BitVec.ofNat 64 5) <<< 61)
    else if a = (s.getReg .x9 <<< 4) + 0x5000 then s.getMem 0x2200 else s.getMem a) = _
  rw [h₀, h₁]
  rfl

private structure LeafHead (s : MachineState) (leaf : Nat) (seed : Node) : Prop where
  pc : s.pc = 0x1020
  regs : LeafRegs s leaf seed

private theorem leaf_run (answer : Tape) (i : Nat) {s : MachineState} {leaf : Nat}
    {seed : Node} (state : LeafHead s leaf seed) (hl : leaf < 448) :
    ∃ t, KTrace image answer i s 27663 143943 881 875 t ∧ LeafHead t (leaf + 1) seed ∧
      ∀ j, j < 448 → arrayNode t 0x5000 j =
        if j = leaf then leafOn answer i leaf seed else arrayNode s 0x5000 j := by
  let next := leafBranch.res.toState s
  have check : Steps image s 1 1 next :=
    block_steps leafBranch (codeAt_drop 0x1020 8 rfl (by decide)) trivial (entry _ state.pc)
  have go : next.pc = 0x1024 := by
    change (if !BitVec.ult (s.getReg .x9) (s.getReg .x18) then (0x11ec : Word) else 0x1024) = _
    rw [state.regs.leafReg, state.regs.leafLimit]
    change (if !BitVec.ult (BitVec.ofNat 64 leaf) (BitVec.ofNat 64 448) then (0x11ec : Word) else 0x1024) = _
    rw [wordUlt (lt_trans hl (by decide)) (by decide)]
    simp [hl]
  let first := startLeaf.res.toState next
  have prep : Steps image next 3 3 first := path_steps startLeaf trivial (entry _ go)
  have head : ChainHead first leaf 0 seed (maskOn answer i leaf seed 0) :=
    ⟨rfl, ⟨⟨⟨state.regs.bases.src, state.regs.bases.dst, state.regs.bases.five⟩,
      state.regs.leafReg, state.regs.leafLimit, state.regs.treeBase, state.regs.seedRegs⟩,
      rfl, rfl, rfl⟩⟩
  obtain ⟨ends, chains, done, endTable, treeFrame⟩ := chain_batch answer i leaf seed hl first head 23 (by decide)
  let b := chainBranch.res.toState ends
  have endBranch : Steps image ends 1 1 b :=
    block_steps chainBranch (codeAt_drop 0x1030 12 rfl (by decide)) trivial (entry _ done.pc)
  have takeBranch : b.pc = 0x1148 := by
    change (if !BitVec.ult (ends.getReg .x22) (ends.getReg .x23) then (0x1148 : Word) else 0x1034) = _
    rw [done.regs.chain, done.regs.chainLimit]
    rfl
  let call := copyWords.res.toState (copyInit.res.toState b)
  have copy : Steps image b 342 342 call := copy_steps b takeBranch
    ⟨done.regs.leaf.bases.src, done.regs.leaf.bases.dst, done.regs.leaf.bases.five⟩
  let q := reqWotsCompress 23 (by decide) 3 leaf 0 (fun c => endsOn answer i leaf seed c.val)
  have packet : hashInput call = q := by
    apply copy_packet b leaf hl done.regs.leaf.leafReg _ _ done.regs.maskReg
    intro c
    change arrayNode ends 0x3800 c.val = _
    rw [endTable _ c.isLt, if_pos c.isLt]
  let after := writeHash call (answer (i + 874) q)
  have hashCall : KTrace image answer (i + 874) call 1 910 7 1 after :=
    KTrace.oneHash (path_ecall copyWords trivial rfl) rfl
      (hashArguments_literal call 448 0x2200 rfl rfl rfl (by decide))
      packet (by change 6 < 7; decide)
  have val : (after.getMem 0x2200,
      ((after.getMem 0x2208 <<< 3) >>> 3) |||
        (rv64_remu (after.getMem 0x2210) (BitVec.ofNat 64 5) <<< 61)) =
      leafOn answer i leaf seed := by
    rw [writeHash_words call (answer (i + 874) q) 0x2200 rfl 0x2200,
      writeHash_words call (answer (i + 874) q) 0x2200 rfl 0x2208,
      writeHash_words call (answer (i + 874) q) 0x2200 rfl 0x2210]
    exact Prod.ext rfl (merkleHiWord _)
  let t := saveLeaf.res.toState after
  have hleaf : after.getReg .x9 = BitVec.ofNat 64 leaf := done.regs.leaf.leafReg
  have hbase : after.getReg .x8 = 0x5000 := done.regs.leaf.treeBase
  have hfive : after.getReg .x13 = 5 := done.regs.leaf.bases.five
  have save : Steps image after 14 17 t :=
    path_steps saveLeaf (saveLeaf_obligs after leaf hl hleaf)
      (pin_entry (pin_entry (pin_entry (entry _ rfl) hbase) (show after.getReg .x12 = 0x2200 from rfl)) hfive)
  have beforeHash : KTrace image answer i s 27648 143016 874 874 call :=
    KTrace.ordinary (check.trans prep) (chains.trans (.ofSteps (endBranch.trans copy)))
  refine ⟨t, (beforeHash.trans (hashCall.trans (.ofSteps save))).costs (by decide) (by decide)
    (by decide) (by decide), ?_, ?_⟩
  · refine ⟨rfl, ⟨⟨rfl, rfl, rfl⟩, ?_, done.regs.leaf.leafLimit, rfl, done.regs.leaf.seedRegs⟩⟩
    change after.getReg .x9 + BitVec.ofNat 64 1 = _
    rw [hleaf, ofNat64_add]
  · have mem (a : Word) (ha : 0x5000 ≤ a.toNat) :
        t.getMem a = writeNode s (treeBase leaf) (leafOn answer i leaf seed) a := by
      rw [saveLeaf_write after leaf a hleaf, val]
      have h := copy_treeFrame b a ha
      unfold writeNode
      rw [writeHash_frame_above call (answer (i + 874) q) a 0x2200 rfl (by
        change 0x2200 + 24 < a.toNat
        omega), h]
      change (if a = treeBase leaf + 8 then (leafOn answer i leaf seed).2
        else if a = treeBase leaf then (leafOn answer i leaf seed).1 else ends.getMem a) = _
      rw [treeFrame a ha]
      rfl
    intro j hj
    exact arrayNode_store (tree_bound leaf hl) (tree_bound j hj)
      (mem _ (tree_low j hj)) (mem _ (tree_high j hj))

private theorem leaf_loop (answer : Tape) (seed : Node) (n leaf : Nat)
    (bound : leaf + n ≤ 448) (s : MachineState) (state : LeafHead s leaf seed) :
    ∃ t, KTrace image answer (875 * leaf) s (27663 * n) (143943 * n)
        (881 * n) (875 * n) t ∧ LeafHead t (leaf + n) seed ∧
      ∀ j, j < 448 → arrayNode t 0x5000 j =
        if leaf ≤ j ∧ j < leaf + n then leafOn answer (875 * j) j seed else arrayNode s 0x5000 j := by
  induction n generalizing leaf s with
  | zero =>
    exact ⟨s, .empty _ _, state, fun j _ => (if_neg (by omega)).symm⟩
  | succ n ih =>
    obtain ⟨m, part, next, updated⟩ := leaf_run answer (875 * leaf) state (by omega)
    obtain ⟨t, rest, done, table⟩ := ih (leaf + 1) (by omega) m next
    have rr : KTrace image answer (875 * leaf + 875) m (27663 * n) (143943 * n) (881 * n) (875 * n) t := by
      convert rest using 1; omega
    refine ⟨t, (part.trans rr).costs (by omega) (by omega) (by omega) (by omega), ?_, ?_⟩
    · convert done using 1; omega
    · intro j hj
      rw [table j hj, updated j hj]
      by_cases last : leaf + 1 ≤ j ∧ j < leaf + 1 + n
      · rw [if_pos last, if_pos (by omega)]
      · rw [if_neg last]
        by_cases same : j = leaf
        · subst j
          simp [show leaf < leaf + (n + 1) by omega]
        · rw [if_neg same, if_neg (by omega)]

/-! ### Partial-top XMSS tree and top-level refinement -/

private structure TreeRegs (s : MachineState) (height count : Nat) : Prop where
  bases : Bases s
  base : s.getReg .x8 = 0x5000
  heightReg : s.getReg .x9 = BitVec.ofNat 64 height
  countReg : s.getReg .x22 = BitVec.ofNat 64 (count / 2)
  fullCount : s.getReg .x18 = BitVec.ofNat 64 count

private structure TreeHead (s : MachineState) (height j count : Nat) : Prop where
  pc : s.pc = 0x1204
  regs : TreeRegs s height count
  parentReg : s.getReg .x19 = BitVec.ofNat 64 j

private theorem xmss_header (height j : Nat) (hh : height < 16) (hj : j < 224) :
    (0x320 : Word) ||| (BitVec.ofNat 64 height <<< 12) ||| (BitVec.ofNat 64 j <<< 16) =
      w0XmssNode 3 height j := by
  change (BitVec.ofNat 64 0x320 ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0XmssNode
  rw [Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt (by omega : j < 4096)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]

private theorem child_addr (j offset : Nat) :
    ((BitVec.ofNat 64 j <<< 5) + BitVec.ofNat 64 (0x5000 + offset)) =
      BitVec.ofNat 64 (0x5000 + 32 * j + offset) := by
  rw [wordShl, ofNat64_add]
  congr 1
  omega

private theorem treeRequest_obligs {s : MachineState} {j : Nat}
    (parent : s.getReg .x19 = BitVec.ofNat 64 j) (hj : j < 224) :
    treeRequest.res.obligs s := by
  have addr (o : Nat) :
      (s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x5000 + o) =
        BitVec.ofNat 64 (0x5000 + 32 * j + o) := by
    rw [parent]
    exact child_addr _ _
  have ok (o : Nat) (ho : o ≤ 24) (hm : o % 8 = 0) :
      accessValid ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x5000 + o)) 8 = true := by
    rw [addr]
    apply validDword
    · have sz : MEMORY_BYTES = 16777216 := rfl
      omega
    · omega
  have ne (o low : Nat) (ho : o ≤ 24) (hl : low < 0x5000) :
      ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x5000 + o)) ≠ BitVec.ofNat 64 low := by
    rw [addr]
    exact ofNat64_ne (by omega) (by omega) (by omega)
  simp only [treeRequest.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  repeat' apply And.intro
  · exact ne 24 0x2000 (by decide) (by decide)
  · exact ne 24 0x2008 (by decide) (by decide)
  · exact ne 24 0x2010 (by decide) (by decide)
  · exact ne 24 0x2018 (by decide) (by decide)
  · exact ne 24 0x2020 (by decide) (by decide)
  · exact ok 24 (by decide) (by decide)
  · exact ne 16 0x2000 (by decide) (by decide)
  · exact ne 16 0x2008 (by decide) (by decide)
  · exact ne 16 0x2010 (by decide) (by decide)
  · exact ne 16 0x2018 (by decide) (by decide)
  · exact ok 16 (by decide) (by decide)
  · exact ne 8 0x2000 (by decide) (by decide)
  · exact ne 8 0x2008 (by decide) (by decide)
  · exact ne 8 0x2010 (by decide) (by decide)
  · exact ok 8 (by decide) (by decide)
  · exact ne 0 0x2000 (by decide) (by decide)
  · exact ne 0 0x2008 (by decide) (by decide)
  · exact ok 0 (by decide) (by decide)

private theorem child_read (s : MachineState) (j : Nat) :
    let a := s.getReg .x19 <<< 5
    s.getReg .x19 = BitVec.ofNat 64 j →
    (s.getMem (a + 0x5000), s.getMem (a + 0x5008)) = arrayNode s 0x5000 (2 * j) ∧
    (s.getMem (a + 0x5010), s.getMem (a + 0x5018)) = arrayNode s 0x5000 (2 * j + 1) := by
  intro a reg
  have e0 : a + 0x5000 = treeBase (2 * j) := by
    change (s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x5000 + 0) = _
    rw [reg, child_addr]
    unfold treeBase
    congr 1
    omega
  have e1 : a + 0x5008 = treeBase (2 * j) + 8 := by
    rw [← e0, BitVec.add_assoc]
    rfl
  have e2 : a + 0x5010 = treeBase (2 * j + 1) := by
    change (s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x5000 + 16) = _
    rw [reg, child_addr]
    unfold treeBase
    congr 1
    omega
  have e3 : a + 0x5018 = treeBase (2 * j + 1) + 8 := by
    rw [← e2, BitVec.add_assoc]
    rfl
  rw [e0, e1, e2, e3]
  exact ⟨rfl, rfl⟩

private theorem tree_packet {s : MachineState} {height j count : Nat}
    (regs : TreeRegs s height count) (parent : s.getReg .x19 = BitVec.ofNat 64 j)
    (hh : height < 16) (hj : j < 224) :
    hashInput (treeRequest.res.toState s) =
      reqXmssNode 3 height j 0 (arrayNode s 0x5000 (2 * j)) (arrayNode s 0x5000 (2 * j + 1)) := by
  let t := treeRequest.res.toState s
  rw [hashInput_block1 t rfl rfl]
  let a := s.getReg .x19 <<< 5
  change qBlock1 ((0x320 : Word) ||| (s.getReg .x9 <<< 12) ||| (s.getReg .x19 <<< 16))
    0 (s.getMem (a + 0x5000)) (s.getMem (a + 0x5008))
    (s.getMem (a + 0x5010)) (s.getMem (a + 0x5018)) 0 0 = _
  obtain ⟨lo, hi⟩ := child_read s j parent
  rw [show s.getMem (a + 0x5000) = _ from congrArg Prod.fst lo,
    show s.getMem (a + 0x5008) = _ from congrArg Prod.snd lo,
    show s.getMem (a + 0x5010) = _ from congrArg Prod.fst hi,
    show s.getMem (a + 0x5018) = _ from congrArg Prod.snd hi,
    regs.heightReg, parent, xmss_header _ _ hh hj]
  rfl

private theorem treeAnswer_store {s : MachineState} {j : Nat}
    (small : j < 224) (reg : s.getReg .x19 = BitVec.ofNat 64 j) :
    treeAnswer.res.obligs s ∧
      ∀ a, (treeAnswer.res.toState s).getMem a =
        writeNode s (treeBase j)
          (s.getMem 0x2200,
            ((s.getMem 0x2208 <<< 3) >>> 3) |||
              (rv64_remu (s.getMem 0x2210) (BitVec.ofNat 64 5) <<< 61)) a := by
  have lo : (s.getReg .x19 <<< 4) + 0x5000 = treeBase j := by
    rw [reg]
    exact slot_addr _ _
  have hi : (s.getReg .x19 <<< 4) + 0x5008 = treeBase j + 8 := by
    rw [← lo, BitVec.add_assoc]
    rfl
  have ok := slot_valid 0x5000 j (by decide)
    (by have sz : MEMORY_BYTES = 16777216 := rfl; omega)
  constructor
  · change accessValid ((s.getReg .x19 <<< 4) + 0x5008) 8 = true ∧
      accessValid ((s.getReg .x19 <<< 4) + 0x5000) 8 = true
    rw [lo, hi]
    exact ⟨ok.2, ok.1⟩
  · intro a
    change (if a = (s.getReg .x19 <<< 4) + 0x5008 then
        ((s.getMem 0x2208 <<< 3) >>> 3) |||
          (rv64_remu (s.getMem 0x2210) (BitVec.ofNat 64 5) <<< 61)
      else if a = (s.getReg .x19 <<< 4) + 0x5000 then s.getMem 0x2200 else s.getMem a) = _
    rw [lo, hi]
    rfl

private def foldValue (answer : Tape) (i height : Nat) (s : MachineState) (j : Nat) : Node :=
  loNode (answer (i + j) (reqXmssNode 3 height j 0
    (arrayNode s 0x5000 (2 * j)) (arrayNode s 0x5000 (2 * j + 1))))

private theorem tree_step (answer : Tape) (i : Nat)
    {s : MachineState} {height j count : Nat} (state : TreeHead s height j count)
    (hh : height < 16) (hc : count ≤ 448) (hj : j < count / 2) :
    ∃ t, KTrace image answer (i + j) s 37 169 1 1 t ∧ TreeHead t height (j + 1) count ∧
      (∀ k, k < 448 → arrayNode t 0x5000 k =
        if k = j then foldValue answer i height s j else arrayNode s 0x5000 k) ∧
      nodeAt t 0x2200 = rawNode (answer (i + j) (reqXmssNode 3 height j 0
        (arrayNode s 0x5000 (2 * j)) (arrayNode s 0x5000 (2 * j + 1)))) := by
  let b := parentBranch.res.toState s
  have go : b.pc = 0x1208 := by
    change (if !BitVec.ult (s.getReg .x19) (s.getReg .x22) then (0x1298 : Word) else 0x1208) = _
    rw [state.parentReg, state.regs.countReg, wordUlt (by omega) (by omega)]
    simp [hj]
  have bregs : TreeRegs b height count :=
    ⟨⟨state.regs.bases.src, state.regs.bases.dst, state.regs.bases.five⟩,
      state.regs.base, state.regs.heightReg, state.regs.countReg, state.regs.fullCount⟩
  have bparent : b.getReg .x19 = BitVec.ofNat 64 j := state.parentReg
  let call := treeRequest.res.toState b
  let q := reqXmssNode 3 height j 0 (arrayNode s 0x5000 (2 * j)) (arrayNode s 0x5000 (2 * j + 1))
  let after := writeHash call (answer (i + j) q)
  let t := treeAnswer.res.toState after
  have branch : Steps image s 1 1 b :=
    block_steps parentBranch (codeAt_drop 0x1204 129 rfl (by decide)) trivial (entry _ state.pc)
  have requestPath : Steps image b 21 21 call := path_steps treeRequest (treeRequest_obligs bparent (by omega))
    (pin_entry (kgBases_entry b _ go bregs.bases.src bregs.bases.dst) bregs.base)
  have packet : hashInput call = q := tree_packet bregs bparent hh (by omega)
  have hashCall : KTrace image answer (i + j) call 1 130 1 1 after :=
    KTrace.oneHash (path_ecall treeRequest (treeRequest_obligs bparent (by omega)) rfl) rfl
      (hashArguments_fixed call rfl rfl rfl) packet (by change 0 < 7; decide)
  have hidx : after.getReg .x19 = BitVec.ofNat 64 j := state.parentReg
  have hfive : after.getReg .x13 = 5 := bregs.bases.five
  obtain ⟨valid, write⟩ := treeAnswer_store (by omega : j < 224) hidx
  have suffix : Steps image after 14 17 t :=
    path_steps treeAnswer valid
      (pin_entry (pin_entry (pin_entry (entry _ rfl) (show after.getReg .x8 = 0x5000 from rfl))
        (show after.getReg .x12 = 0x2200 from rfl)) hfive)
  have val : (after.getMem 0x2200,
      ((after.getMem 0x2208 <<< 3) >>> 3) |||
        (rv64_remu (after.getMem 0x2210) (BitVec.ofNat 64 5) <<< 61)) =
      foldValue answer i height s j := by
    rw [writeHash_words call (answer (i + j) q) 0x2200 rfl 0x2200,
      writeHash_words call (answer (i + j) q) 0x2200 rfl 0x2208,
      writeHash_words call (answer (i + j) q) 0x2200 rfl 0x2210]
    exact Prod.ext rfl (merkleHiWord _)
  refine ⟨t, KTrace.ordinary (branch.trans requestPath) (hashCall.trans (.ofSteps suffix)),
    ⟨rfl, ⟨⟨rfl, rfl, rfl⟩, rfl, state.regs.heightReg, state.regs.countReg, state.regs.fullCount⟩, ?_⟩, ?_, ?_⟩
  · change after.getReg .x19 + BitVec.ofNat 64 1 = _
    rw [hidx, ofNat64_add]
  · have mem (a : Word) (ha : 0x5000 ≤ a.toNat) :
        t.getMem a = writeNode s (treeBase j) (foldValue answer i height s j) a := by
      rw [write a, val]
      unfold writeNode
      rw [writeHash_frame_above call (answer (i + j) q) a 0x2200 rfl (by
        change 0x2200 + 24 < a.toNat
        omega), result_frame_const_above treeRequest.res b 0x5000 a ha (by decide)]
      rfl
    intro k hk
    exact arrayNode_store (tree_bound j (by omega)) (tree_bound k hk)
      (mem _ (tree_low k hk)) (mem _ (tree_high k hk))
  · have hb : (treeBase j).toNat = 0x5000 + 16 * j :=
      smallWord _ (by have := tree_bound j (by omega); omega)
    have fits : (treeBase j).toNat + 8 < 2 ^ 64 := by
      rw [hb]
      have := tree_bound j (by omega)
      exact lt_trans (by omega) (by decide)
    have h2200 : t.getMem 0x2200 = after.getMem 0x2200 := by
      rw [write 0x2200, writeNode_outside _ _ _ _
        (Or.inl (by rw [hb, show (0x2200 : Word).toNat = 0x2200 from rfl]; omega)) fits]
    have h2208 : t.getMem (0x2200 + 8) = after.getMem (0x2200 + 8) := by
      rw [write (0x2200 + 8), writeNode_outside _ _ _ _
        (Or.inl (by rw [hb, show (0x2200 + 8 : Word).toNat = 0x2208 from rfl]; omega)) fits]
    rw [nodeAt, h2200, h2208, show (0x2200 : Word) + 8 = 0x2208 from rfl,
      writeHash_words call (answer (i + j) q) 0x2200 rfl 0x2200,
      writeHash_words call (answer (i + j) q) 0x2200 rfl 0x2208]
    rfl

private theorem tree_node_loop (answer : Tape) (i height count p : Nat) (s : MachineState)
    (start : TreeHead s height 0 count) (hh : height < 16) (hb : count ≤ 448) (hp : p ≤ count / 2) :
    ∃ t, KTrace image answer i s (37 * p) (169 * p) p p t ∧ TreeHead t height p count ∧
      (∀ j < 448, arrayNode t 0x5000 j =
        if j < p then foldValue answer i height s j else arrayNode s 0x5000 j) ∧
      (0 < p → nodeAt t 0x2200 = rawNode (answer (i + (p - 1))
        (reqXmssNode 3 height (p - 1) 0 (arrayNode s 0x5000 (2 * (p - 1)))
          (arrayNode s 0x5000 (2 * (p - 1) + 1))))) := by
  induction p with
  | zero =>
    exact ⟨s, .empty _ _, start, fun j _ => (if_neg (Nat.not_lt_zero j)).symm,
      fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
  | succ p ih =>
    obtain ⟨m, done, cursor, table, _⟩ := ih (by omega)
    obtain ⟨t, next, state, mem, root⟩ := tree_step answer i cursor hh hb (by omega)
    have l : arrayNode m 0x5000 (2 * p) = arrayNode s 0x5000 (2 * p) :=
      (table _ (by omega)).trans (if_neg (by omega))
    have r : arrayNode m 0x5000 (2 * p + 1) = arrayNode s 0x5000 (2 * p + 1) :=
      (table _ (by omega)).trans (if_neg (by omega))
    refine ⟨t, (done.trans next).costs (by omega) (by omega) (by omega) (by omega), state, ?_, ?_⟩
    · intro j hj
      rw [mem j (by omega)]
      by_cases same : j = p
      · subst j
        rw [if_pos rfl, if_pos (by omega)]
        unfold foldValue
        rw [l, r]
      · rw [if_neg same, table j hj]
        have eq : (j < p) ↔ (j < p + 1) := by omega
        simp only [eq]
    · intro _
      simpa only [Nat.add_sub_cancel, l, r] using root

private structure LevelHead (s : MachineState) (height cnt : Nat) : Prop where
  pc : s.pc = 0x11f4
  bases : Bases s
  base : s.getReg .x8 = 0x5000
  heightReg : s.getReg .x9 = BitVec.ofNat 64 height
  countReg : s.getReg .x18 = BitVec.ofNat 64 cnt

private theorem begin_tree (s : MachineState) (seed : Node) (head : LeafHead s 448 seed) :
    let t := beginTree.res.toState s
    Steps image s 3 3 t ∧ LevelHead t 1 448 ∧ ∀ j, arrayNode t 0x5000 j = arrayNode s 0x5000 j :=
  ⟨path_steps beginTree trivial (pin_entry (pin_entry (entry _ head.pc) head.regs.leafReg) head.regs.leafLimit),
    ⟨rfl, ⟨head.regs.bases.src, head.regs.bases.dst, head.regs.bases.five⟩,
      head.regs.treeBase, rfl, rfl⟩, fun _ => rfl⟩

private theorem count_shift (n : Nat) (hn : n < 4096) :
    BitVec.ofNat 64 n >>> (1 : Nat) = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  have h₁ : n < 2 ^ 64 := lt_trans hn (by decide)
  have h₂ : n / 2 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) h₁
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  change n % 2 ^ 64 / 2 = (n / 2) % 2 ^ 64
  rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]

private theorem begin_level (s : MachineState) (height cnt : Nat) (hc : 1 < cnt) (hb : cnt ≤ 448)
    (cursor : LevelHead s height cnt) :
    ∃ t, Steps image s 4 4 t ∧ TreeHead t height 0 cnt ∧
      (∀ j, arrayNode t 0x5000 j = arrayNode s 0x5000 j) ∧
      ∀ a : Word, a.toNat < 0x5000 → t.getMem a = s.getMem a := by
  let a := levelTest.res.toState s
  let b := levelBranch.res.toState a
  let t := beginLevel.res.toState b
  have pre : Steps image s 1 1 a := path_steps levelTest trivial (entry _ cursor.pc)
  have br : Steps image a 1 1 b :=
    block_steps levelBranch (codeAt_drop 0x11f8 126 rfl (by decide)) trivial (entry _ rfl)
  have go : b.pc = 0x11fc := by
    change (if !BitVec.ult (BitVec.ofNat 64 1) (s.getReg .x18) then (0x12d4 : Word) else 0x11fc) = _
    rw [cursor.countReg, wordUlt (by decide) (lt_of_le_of_lt hb (by decide))]
    simp [hc]
  have post : Steps image b 2 2 t := path_steps beginLevel trivial (entry _ go)
  have count : t.getReg .x22 = BitVec.ofNat 64 (cnt / 2) := by
    change s.getReg .x18 >>> (1 : Nat) = _
    rw [cursor.countReg]
    exact count_shift cnt (by omega)
  exact ⟨t, pre.trans (br.trans post),
    ⟨rfl, ⟨⟨cursor.bases.src, cursor.bases.dst, cursor.bases.five⟩,
      cursor.base, cursor.heightReg, count, cursor.countReg⟩, rfl⟩,
    fun _ => rfl, fun _ _ => rfl⟩

private theorem parity_word (n : Nat) (hn : n ≤ 448) :
    BitVec.ofNat 64 n &&& (1 : Word) = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  have hb : n < 2 ^ 64 := lt_of_le_of_lt hn (by decide)
  have hp : n % 2 < 2 ^ 64 := lt_trans (Nat.mod_lt n (by decide)) (by decide : 2 < 2 ^ 64)
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hp,
    show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem advance_level (s : MachineState) (height cnt : Nat) (hc : 1 < cnt) (hb : cnt ≤ 448)
    (shape : cnt % 2 = 0 ∨ cnt = 7) (cursor : TreeHead s height (cnt / 2) cnt) :
    ∃ t, Steps image s (7 + (if cnt = 7 then 9 else 0)) (7 + (if cnt = 7 then 9 else 0)) t ∧
      LevelHead t (height + 1) ((cnt + 1) / 2) ∧
      (∀ j < (cnt + 1) / 2, arrayNode t 0x5000 j =
        if j < cnt / 2 then arrayNode s 0x5000 j else arrayNode s 0x5000 (2 * j)) ∧
      ∀ a : Word, a.toNat < 0x5000 → t.getMem a = s.getMem a := by
  let a := parentBranch.res.toState s
  let b := oddTest.res.toState a
  let m := oddBranch.res.toState b
  have br : Steps image s 1 1 a :=
    block_steps parentBranch (codeAt_drop 0x1204 129 rfl (by decide)) trivial (entry _ cursor.pc)
  have go : a.pc = 0x1298 := by
    change (if !BitVec.ult (s.getReg .x19) (s.getReg .x22) then (0x1298 : Word) else 0x1208) = _
    rw [cursor.parentReg, cursor.regs.countReg]
    simp [BitVec.ult]
  have tst : Steps image a 1 1 b := path_steps oddTest trivial (entry _ go)
  have chk : Steps image b 1 1 m :=
    block_steps oddBranch (codeAt_drop 0x129c 167 rfl (by decide)) trivial (entry _ rfl)
  have test : m.pc = if cnt % 2 = 0 then 0x12c4 else 0x12a0 := by
    change (if (s.getReg .x18 &&& (1 : Word)) == 0 then (0x12c4 : Word) else 0x12a0) = _
    rw [cursor.regs.fullCount, parity_word _ hb]
    by_cases h : cnt % 2 = 0
    · rw [h]; rfl
    · have h₁ : cnt % 2 = 1 := by omega
      rw [h₁]; rfl
  have next (z : MachineState) (hpc : z.pc = 0x12c4) (bases : Bases z)
      (base : z.getReg .x8 = 0x5000) (heightReg : z.getReg .x9 = BitVec.ofNat 64 height)
      (countReg : z.getReg .x18 = BitVec.ofNat 64 cnt) :
      Steps image z 4 4 (advanceLevel.res.toState z) ∧
        LevelHead (advanceLevel.res.toState z) (height + 1) ((cnt + 1) / 2) := by
    refine ⟨path_steps advanceLevel trivial (entry _ hpc), rfl,
      ⟨bases.src, bases.dst, bases.five⟩, base, ?_, ?_⟩
    · change z.getReg .x9 + BitVec.ofNat 64 1 = _
      rw [heightReg, ofNat64_add]
    · change (z.getReg .x18 + BitVec.ofNat 64 1) >>> (1 : Nat) = _
      rw [countReg, ofNat64_add]
      exact count_shift (cnt + 1) (by omega)
  rcases shape with even | seven
  · have ne : cnt ≠ 7 := by omega
    obtain ⟨adv, hd⟩ := next m (test.trans (if_pos even))
      ⟨cursor.regs.bases.src, cursor.regs.bases.dst, cursor.regs.bases.five⟩
      cursor.regs.base cursor.regs.heightReg cursor.regs.fullCount
    simp only [if_neg ne, Nat.add_zero]
    refine ⟨_, br.trans (tst.trans (chk.trans adv)), hd, ?_, fun _ _ => rfl⟩
    intro j hj
    exact (if_pos (by omega : j < cnt / 2)).symm
  · subst cnt
    let z := promoteOdd.res.toState m
    have cp : Steps image m 9 9 z := path_steps promoteOdd trivial
      (pin_entry (pin_entry (pin_entry (entry _ (test.trans (if_neg (by decide)))) cursor.regs.base)
        cursor.regs.fullCount) cursor.regs.countReg)
    obtain ⟨adv, hd⟩ := next z rfl
      ⟨cursor.regs.bases.src, cursor.regs.bases.dst, cursor.regs.bases.five⟩
      rfl cursor.regs.heightReg rfl
    refine ⟨_, br.trans (tst.trans (chk.trans (cp.trans adv))), hd, ?_, ?_⟩
    · intro j hj
      have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> rfl
    · intro addr ha
      exact result_frame_outside_constants promoteOdd.res m 0x5000 0x6000 addr (Or.inl ha) (by decide)

private def activeCount (remaining : Nat) : Nat := xmssLevelCount 448 (9 - remaining)

private theorem activeCount_step (n : Nat) (hn : n < 9) :
    activeCount n = (activeCount (n + 1) + 1) / 2 := by
  unfold activeCount
  rw [show 9 - n = (9 - (n + 1)) + 1 by omega, xmssLevelCount_succ_right]

private theorem activeCount_shape (n : Nat) (hn : n < 9) :
    let c := activeCount (n + 1)
    1 < c ∧ c ≤ 448 ∧ (c % 2 = 0 ∨ c = 7) := by
  interval_cases n <;> decide

private def treeCost (per : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => per * (activeCount (n + 1) / 2) + 11 + (if activeCount (n + 1) = 7 then 9 else 0) + treeCost per n

private def refTree (h : Hash) (seed : Node) : Nat → Nat → Node :=
  xmssNodeF h seed layer 0

private theorem tree_levels (answer : Tape) (i n : Nat) (hn : n ≤ 9) (s : MachineState)
    (seed : Node) (cursor : LevelHead s (10 - n) (activeCount n))
    (table : ∀ h : Hash, answer = (fun _ => h) →
      ∀ j < activeCount n, arrayNode s 0x5000 j = refTree h seed (9 - n) j)
    (root2200 : n = 0 → ∀ h : Hash, answer = (fun _ => h) →
      nodeAt s 0x2200 = rawNode (xmssRootF h seed layer 0#64)) :
    ∃ t, KTrace image answer i s (treeCost 37 n) (treeCost 169 n)
      (activeCount n - 1) (activeCount n - 1) t ∧ LevelHead t 10 1 ∧
      (∀ h : Hash, answer = (fun _ => h) →
        nodeAt t 0x2200 = rawNode (xmssRootF h seed layer 0#64)) := by
  induction n generalizing i s with
  | zero => exact ⟨s, .empty _ _, cursor, root2200 rfl⟩
  | succ n ih =>
    let cnt := activeCount (n + 1)
    let pairs := cnt / 2
    obtain ⟨hc, hb, shape⟩ := activeCount_shape n (by omega)
    have count_next : activeCount n = (cnt + 1) / 2 := activeCount_step n (by omega)
    let height := 10 - (n + 1)
    obtain ⟨first, prep, begin, mem, _⟩ := begin_level s height cnt hc hb cursor
    obtain ⟨mid, nodes, used, folded, lastRoot⟩ := tree_node_loop answer i height cnt pairs first begin
      (by dsimp [height]; omega) hb (Nat.le_refl _)
    obtain ⟨last, advance, next, updated, below⟩ := advance_level mid height cnt hc hb shape used
    have ht : 9 - n = (9 - (n + 1)) + 1 := by omega
    have he : height = (9 - (n + 1)) + 1 := by dsimp [height]; omega
    have nextHead : LevelHead last (10 - n) (activeCount n) := by
      rw [show 10 - n = height + 1 by dsimp [height]; omega, count_next]
      exact next
    have nextTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < activeCount n) :
        arrayNode last 0x5000 j = refTree h seed (9 - n) j := by
      have hj' : j < (cnt + 1) / 2 := count_next ▸ hj
      have lj : 2 * j < cnt := by omega
      have hbranch : j < pairs ↔ 2 * j + 1 < cnt := by dsimp [pairs]; omega
      rw [updated j hj', ht]
      change _ = if 2 * j + 1 < cnt then
        loNode (h (reqXmssNode 3 ((9 - (n + 1)) + 1) j 0
          (refTree h seed (9 - (n + 1)) (2 * j)) (refTree h seed (9 - (n + 1)) (2 * j + 1))))
        else refTree h seed (9 - (n + 1)) (2 * j)
      have jc : j < 448 := by omega
      by_cases paired : j < pairs
      · rw [if_pos paired, if_pos (hbranch.mp paired), folded j jc, if_pos paired]
        unfold foldValue
        rw [ha, mem, mem, table h ha (2 * j) lj, table h ha (2 * j + 1) (hbranch.mp paired), he]
      · rw [if_neg paired, if_neg (mt hbranch.mpr paired), folded _ (by omega),
          if_neg (by omega : ¬ 2 * j < pairs), mem]
        exact table h ha (2 * j) lj
    have nextRoot2200 : n = 0 → ∀ h : Hash, answer = (fun _ => h) →
        nodeAt last 0x2200 = rawNode (xmssRootF h seed layer 0#64) := by
      intro hn0 h ha
      subst hn0
      have hmem2200 : last.getMem 0x2200 = mid.getMem 0x2200 := below _ (by decide)
      have hmem2208 : last.getMem (0x2200 + 8) = mid.getMem (0x2200 + 8) := below _ (by decide)
      have hnode : nodeAt last 0x2200 = nodeAt mid 0x2200 := Prod.ext hmem2200 hmem2208
      rw [hnode, lastRoot (by dsimp [pairs, cnt]; decide)]
      have hp0 : pairs - 1 = 0 := by dsimp [pairs, cnt]; decide
      have hh9 : height = 9 := by dsimp [height]
      rw [hp0, hh9, ha]
      have h0 : arrayNode first 0x5000 0 = refTree h seed 8 0 := by
        rw [mem, table h ha 0 (by dsimp [cnt]; decide)]
      have h1 : arrayNode first 0x5000 1 = refTree h seed 8 1 := by
        rw [mem, table h ha 1 (by dsimp [cnt]; decide)]
      rw [h0, h1]
      rfl
    obtain ⟨t, rest, done, root⟩ := ih (i + pairs) (by omega) last nextHead nextTable nextRoot2200
    have path := KTrace.ordinary prep (nodes.trans (KTrace.ordinary advance rest))
    have counts : pairs + (activeCount n - 1) = cnt - 1 := by dsimp [pairs]; omega
    refine ⟨t, path.costs ?_ ?_ counts counts, done, root⟩
    · change treeCost 37 n + (7 + (if cnt = 7 then 9 else 0)) + 37 * pairs + 4 =
        37 * pairs + 11 + (if cnt = 7 then 9 else 0) + treeCost 37 n
      omega
    · change 4 + (169 * pairs + (7 + (if cnt = 7 then 9 else 0) + treeCost 169 n)) =
        169 * pairs + 11 + (if cnt = 7 then 9 else 0) + treeCost 169 n
      omega

private theorem unpackNode_inj : Function.Injective unpackNode16 := by
  intro a b eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 64
  · have e := congrArg (fun n : Node => n.1.getLsbD i) eq
    simpa only [unpackNode16, BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and,
      Nat.zero_add] using e
  · have hn : i - 64 < 64 := by omega
    have sum : 64 + (i - 64) = i := by omega
    have e := congrArg (fun n : Node => n.2.getLsbD (i - 64)) eq
    simpa only [unpackNode16, BitVec.getLsbD_extractLsb', hn, decide_true, Bool.true_and, sum] using e

private theorem returnRoot_output (s : MachineState) :
    readOutput V3.Images.submission.sizes V3.Images.submission.layout .keygen
        (returnRoot.res.toState s) =
      packNode16 (nodeAt s 0x2200) := by
  let t := returnRoot.res.toState s
  change readBuffer t 32 16 = _
  apply unpackNode_inj
  rw [unpackNode16_packNode16, readBuffer_packWords t 32 2 (by decide) (by decide)]
  let words : Fin 2 → Word := fun j => t.getMem (BitVec.ofNat 64 (32 + 8 * j.val))
  change (unpackWord (packWords 2 words) 0, unpackWord (packWords 2 words) 1) = _
  rw [unpackWord_packWords, unpackWord_packWords]
  rfl

private theorem keygen_trace (answer : Tape) (sk : SecretKey) :
    ∃ k c t, k < 15000000 ∧ c < 70000000 ∧
      KTrace image answer 0 (loaded sk) k c 395135 392447 t ∧
      fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧
      (∀ h : Hash, answer = (fun _ => h) →
        readOutput V3.Images.submission.sizes V3.Images.submission.layout .keygen t = v3KeygenF h sk) := by
  let seed := skSeedOf sk
  let s := setup.res.toState (loaded sk)
  have head : LeafHead s 0 seed := ⟨rfl, ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, setup_seed sk⟩⟩
  obtain ⟨leaves, trace, done, table⟩ := leaf_loop answer seed 448 0 (by decide) s head
  obtain ⟨prep, cursor, keep⟩ := begin_tree leaves seed done
  let first := beginTree.res.toState leaves
  have initTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < activeCount 9) :
      arrayNode first 0x5000 j = refTree h seed (9 - 9) j := by
    change j < 448 at hj
    rw [keep, table j hj, if_pos ⟨by omega, hj⟩, ha]
    exact leafOn_const h _ _ seed
  obtain ⟨rootState, merkle, finished, rootValue⟩ :=
    tree_levels answer 392000 9 (by decide) first seed cursor initTable
      (fun h0 => absurd h0 (by decide))
  let a := levelTest.res.toState rootState
  let b := levelBranch.res.toState a
  have pre : Steps image rootState 1 1 a := path_steps levelTest trivial (entry _ finished.pc)
  have branch : Steps image a 1 1 b :=
    block_steps levelBranch (codeAt_drop 0x11f8 126 rfl (by decide)) trivial (entry _ rfl)
  have go : b.pc = 0x12d4 := by
    change (if !BitVec.ult (1 : Word) (rootState.getReg .x18) then (0x12d4 : Word) else 0x11fc) = _
    rw [finished.countReg]
    rfl
  let t := returnRoot.res.toState b
  have finish : Steps image b 5 5 t :=
    path_steps returnRoot trivial (pin_entry (entry _ go) finished.bases.dst)
  have path := KTrace.ordinary (setup_path sk)
    ((trace.trans (KTrace.ordinary prep merkle)).trans
      (KTrace.ofSteps (i := 392447) (answer := answer) (pre.trans (branch.trans finish))))
  refine ⟨_, _, t, by decide, by decide, path, path_ecall returnRoot trivial rfl, rfl, rfl, ?_⟩
  intro h ha
  have hv : nodeAt b 0x2200 = rawNode (xmssRootF h seed layer 0#64) := rootValue h ha
  rw [returnRoot_output, hv]
  rfl

private theorem keygen_summary (h : Hash) (sk : SecretKey) :
    let p := V3.Images.submission.run .keygen sk
    (evalWithAnswerFn h p).output = some (Spec.v3KeygenF h sk) ∧
    (evalWithAnswerFn h p).compressions = 395135 ∧
    Spec.hashCalls h p = 392447 ∧ (evalWithAnswerFn h p).cycles < CYCLE_LIMIT := by
  obtain ⟨k, c, t, hk, hc, path, ecall, service, exitCode, result⟩ := keygen_trace (fun _ => h) sk
  let fuel := CYCLE_LIMIT - k - 1
  have steps : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  have leftover := execute_halt fuel ecall service
  rw [if_pos exitCode] at leftover
  have ev := path.evaluate (fuel + 1)
  rw [steps, leftover] at ev
  have run := result h rfl
  dsimp only
  unfold Submission.run
  simp only [evalWithAnswerFn_bind, Spec.hashCalls_bind]
  change evalWithAnswerFn h (execute (V3.Images.submission.image .keygen) CYCLE_LIMIT
    (initialState V3.Images.submission .keygen sk)) = _ ∧
    Spec.hashCalls h (execute (V3.Images.submission.image .keygen) CYCLE_LIMIT
      (initialState V3.Images.submission .keygen sk)) = _ at ev
  rw [ev.1, ev.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change some (readOutput V3.Images.submission.sizes V3.Images.submission.layout .keygen t) = _
    rw [run]
  · rfl
  · simp [Spec.hashCalls_pure]
  · change c + 1 < CYCLE_LIMIT
    unfold CYCLE_LIMIT
    omega

theorem keygen_output (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (V3.Images.submission.run .keygen sk)).output = some (Spec.v3KeygenF h sk) :=
  (keygen_summary h sk).1

theorem keygen_compressions (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (V3.Images.submission.run .keygen sk)).compressions ≤ Spec.KEYGEN_COMPS :=
  (keygen_summary h sk).2.1.le

theorem keygen_compressions_le_budget (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (V3.Images.submission.run .keygen sk)).compressions ≤ BUDGET_KEYGEN :=
  (keygen_compressions h sk).trans (by decide)

theorem keygen_calls (h : Hash) (sk : SecretKey) :
    Spec.KEYGEN_CALLS ≤ Spec.hashCalls h (V3.Images.submission.run .keygen sk) :=
  (keygen_summary h sk).2.2.1.ge

theorem keygen_cycles (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (V3.Images.submission.run .keygen sk)).cycles < CYCLE_LIMIT :=
  (keygen_summary h sk).2.2.2

theorem keygen_queries_bounded (sk : SecretKey) :
    Spec.AllQueriesBounded (V3.Images.submission.run .keygen sk) := by
  unfold Submission.run
  apply Spec.allQueriesBounded_bind _ (fun _ => Spec.allQueriesBounded_pure _)
  apply allQueriesBounded_of_tapes _ 0
  intro answer
  obtain ⟨k, _, _, hk, _, path, ecall, service, _, _⟩ := keygen_trace answer sk
  let fuel := CYCLE_LIMIT - k - 1
  have steps : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  rw [← steps]
  apply path.boundedOn
  rw [execute_halt fuel ecall service]
  rfl

end ShrincsGolfCandidate.R2a.KeygenRefinement
