import ShrincsGolfCandidate.V3.R2aMaps
import ShrincsGolfCandidate.R2a.Spec

/-!
# R2a verifier: shared trace and node-form facts

`VTrace` is `RvCommon.Trace` with the HASH bound raised to seven blocks (the R2a layer-3
compress reads 448 bytes). Every B1 block trace lifts into it (`Trace.toV`). The node-form
lemmas identify the registers the patched helpers compute with the R2a request maps
(`R2a.Requests.loNode129`, `loNode`, `chainToMerkle`).
-/

namespace ShrincsGolfCandidate.V3.R2aVerifyCommon

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv RvCommon R2aMaps

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-! ### Seven-block trace -/

inductive VTrace (image : Image) (answer : Tape) :
    Nat → MachineState → Nat → Nat → Nat → Nat → MachineState → Prop where
  | empty (i s) : VTrace image answer i s 0 0 0 0 s
  | ordinary {i s t u k c b q k' c'} (step : Steps image s k' c' t)
      (tail : VTrace image answer i t k c b q u) :
      VTrace image answer i s (k + k') (c' + c) b q u
  | hash {i s u k c b q}
      (fetchEcall : fetch image s = some (.base .ECALL))
      (service : s.getReg .x5 = 0)
      (valid : hashArgumentsValid s = true)
      (bounded : (hashInput s).1 < 7)
      (tail : VTrace image answer (i + 1) (writeHash s (answer i (hashInput s))) k c b q u) :
      VTrace image answer i s (k + 1) (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks + c)
        ((hashInput s).blocks + b) (q + 1) u

theorem VTrace.trans {image : Image} {answer : Tape} {i s t u k c b q k' c' b' q'}
    (first : VTrace image answer i s k c b q t)
    (last : VTrace image answer (i + q) t k' c' b' q' u) :
    VTrace image answer i s (k' + k) (c + c') (b + b') (q + q') u := by
  induction first with
  | empty => simpa using last
  | ordinary step tail ih =>
      simpa only [Nat.add_assoc] using VTrace.ordinary step (ih last)
  | @hash i s t k c b q hf hs hv hb tail ih =>
      have h := VTrace.hash hf hs hv hb (ih (by
        convert last using 1
        omega))
      convert h using 1 <;> omega

/-- Every B1 block trace (queries of at most six blocks) is a seven-block trace. -/
theorem Trace.toV {image : Image} {answer : Tape} {i s k c b q t}
    (path : Trace image answer i s k c b q t) : VTrace image answer i s k c b q t := by
  induction path with
  | empty => exact .empty _ _
  | ordinary step _ ih => exact .ordinary step ih
  | hash hf hs hv hb _ ih => exact .hash hf hs hv (by omega) ih

def boundedOn {α : Type} (p : OracleComp HashSpec α) (answer : Tape) : Nat → Bool :=
  OracleComp.construct (fun _ _ => true)
    (fun q _ next i => decide (q.1 < 7) && next (answer i q) (i + 1)) p

theorem allQueriesBounded_of_tapes {α : Type} (p : OracleComp HashSpec α)
    (i : Nat) (h : ∀ answer, boundedOn p answer i = true) :
    R2a.Spec.AllQueriesBounded p := by
  induction p using OracleComp.inductionOn generalizing i with
  | pure a => exact R2a.Spec.allQueriesBounded_pure a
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

theorem VTrace.boundedOn {image : Image} {answer : Tape} {i s k c b q t}
    (path : VTrace image answer i s k c b q t) (fuel : Nat)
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
        R2aVerifyCommon.boundedOn (_ <$> execute image _ (writeHash s (answer i (hashInput s))))
          answer (i + 1)) = true
      have index : i + 1 + q = i + (q + 1) := by omega
      rw [boundedOn_map, ih (index ▸ last)]
      simp [hb]

theorem hashCalls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    R2a.Spec.hashCalls h (f <$> p) = R2a.Spec.hashCalls h p := by
  rw [map_eq_bind_pure_comp, R2a.Spec.hashCalls_bind]
  simp [R2a.Spec.hashCalls_pure]

theorem VTrace.evaluate {image : Image} {h : Hash} {i s k c b q t}
    (path : VTrace image (fun _ => h) i s k c b q t) (fuel : Nat) :
    evalWithAnswerFn h (execute image (fuel + k) s) =
      (evalWithAnswerFn h (execute image fuel t)).charge c b ∧
    R2a.Spec.hashCalls h (execute image (fuel + k) s) =
      q + R2a.Spec.hashCalls h (execute image fuel t) := by
  have aux (answer : Tape) {i s k c b q t}
      (path : VTrace image answer i s k c b q t) (ha : answer = fun _ => h) :
      evalWithAnswerFn h (execute image (fuel + k) s) =
        (evalWithAnswerFn h (execute image fuel t)).charge c b ∧
      R2a.Spec.hashCalls h (execute image (fuel + k) s) =
        q + R2a.Spec.hashCalls h (execute image fuel t) := by
    induction path with
    | empty => simp
    | ordinary steps tail ih =>
        rw [← Nat.add_assoc, steps.execute, hashCalls_map, evalWithAnswerFn_map', ih.1, ih.2]
        simp
    | @hash i s t k c b q hf hs hv hb tail ih =>
        rw [← Nat.add_assoc, execute_hash _ hf hs hv, evalWithAnswerFn_bind, R2a.Spec.hashCalls_bind]
        change evalWithAnswerFn h (_ <$> execute image (fuel + k) (writeHash s (h (hashInput s)))) = _ ∧
          1 + R2a.Spec.hashCalls h (_ <$> execute image (fuel + k) (writeHash s (h (hashInput s)))) = _
        rw [← show answer i (hashInput s) = h (hashInput s) by rw [ha]]
        rw [evalWithAnswerFn_map', hashCalls_map, ih.1, ih.2]
        simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  exact aux _ path rfl

theorem VTrace.ofSteps {image : Image} {answer : Tape} {i : Nat}
    {s t : MachineState} {k c : Nat} (path : Steps image s k c t) :
    VTrace image answer i s k c 0 0 t :=
  by simpa only [Nat.zero_add, Nat.add_zero] using
    VTrace.ordinary path (VTrace.empty (image := image) (answer := answer) i t)

theorem VTrace.costs {image : Image} {answer : Tape} {i : Nat}
    {s t : MachineState} {k c b q k' c' b' q' : Nat}
    (path : VTrace image answer i s k c b q t)
    (hk : k = k') (hc : c = c') (hb : b = b') (hq : q = q') :
    VTrace image answer i s k' c' b' q' t := by
  subst hk hc hb hq
  exact path

theorem VTrace.oneHash {image : Image} {answer : Tape} {i : Nat} {s : MachineState} {q : Query}
    (hf : fetch image s = some (.base .ECALL)) (service : s.getReg .x5 = 0)
    (valid : hashArgumentsValid s = true) (packet : hashInput s = q) (bounded : q.1 < 7) :
    VTrace image answer i s 1 (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks 1
      (writeHash s (answer i q)) := by
  subst q
  exact VTrace.hash hf service valid bounded (.empty _ _)

/-! ### Node forms computed by the helpers -/

theorem loNode129_fst (ans : BitVec 256) :
    (R2a.Requests.loNode129 ans).1 = ans.extractLsb' 0 64 := rfl

theorem loNode129_hi (ans : BitVec 256) :
    (R2a.Requests.loNode129 ans).2.1 =
      chainHi (ans.extractLsb' 64 64) (rv64_remu (ans.extractLsb' 128 64) 5) := by
  rw [chainHi_of_answer]
  show BitVec.ofNat 64 ((ans.extractLsb' 64 62).toNat + 2 ^ 62 * (digit5 ans % 4)) = _
  rw [Nat.mul_comm (2 ^ 62)]

theorem loNode129_top (ans : BitVec 256) :
    R2a.Requests.topBit64 (R2a.Requests.loNode129 ans).2.2 =
      chainTop (rv64_remu (ans.extractLsb' 128 64) 5) := by
  rw [chainTop_of_answer]
  show BitVec.ofNat 64 (BitVec.ofNat 1 (digit5 ans / 4)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := digit5_lt ans; omega)]

theorem loNode_fst (ans : BitVec 256) :
    (R2a.Requests.loNode ans).1 = ans.extractLsb' 0 64 := rfl

theorem loNode_hi (ans : BitVec 256) :
    (R2a.Requests.loNode ans).2 =
      merkleHi (ans.extractLsb' 64 64) (rv64_remu (ans.extractLsb' 128 64) 5) := by
  rw [merkleHi_of_answer]
  show BitVec.ofNat 64 ((ans.extractLsb' 64 61).toNat + 2 ^ 61 * digit5 ans) = _
  rw [Nat.mul_comm (2 ^ 61)]

/-- `H_ITEM7` on a chain node held as (high word, top word). -/
theorem chainToMerkle_hi (n : R2a.Requests.Node129) :
    chainToMerkleHi n.2.1 (R2a.Requests.topBit64 n.2.2) = (R2a.Requests.chainToMerkle n).2 := by
  have ht : n.2.2.toNat < 2 := n.2.2.isLt
  have h4 : n.2.1.toNat / 2 ^ 62 < 4 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact lt_of_lt_of_le n.2.1.isLt (by norm_num)
  have hs : n.2.1 >>> 62 = BitVec.ofNat 64 (n.2.1.toNat / 2 ^ 62) := by
    apply BitVec.eq_of_toNat_eq
    rw [ushift_div _ 62 (by decide), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans h4 (by norm_num))]
  have hfit : n.2.1.toNat / 2 ^ 62 + n.2.2.toNat * 2 ^ 2 < 8 := by
    simp only [Nat.reducePow]; omega
  have hd : (n.2.1 >>> 62 ||| R2a.Requests.topBit64 n.2.2 <<< 2) =
      BitVec.ofNat 64 (n.2.1.toNat / 2 ^ 62 + n.2.2.toNat * 2 ^ 2) := by
    rw [hs]
    exact word_or_shift _ _ 2 (by simp only [Nat.reducePow]; omega)
      (lt_trans hfit (by norm_num))
  have hdn : (BitVec.ofNat 64 (n.2.1.toNat / 2 ^ 62 + n.2.2.toNat * 2 ^ 2)).toNat =
      n.2.1.toNat / 2 ^ 62 + n.2.2.toNat * 2 ^ 2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hfit (by norm_num))]
  unfold chainToMerkleHi
  rw [hd, merkleHi_spec _ _ (by rw [hdn]; exact hfit), hdn]
  show _ = BitVec.ofNat 64 (n.2.1.toNat % 2 ^ 61 + 2 ^ 61 * (n.2.1.toNat / 2 ^ 62 + 4 * n.2.2.toNat))
  congr 1
  ring

/-! ### Raw 256-bit roots and the decoded codeword index -/

/-- The four little-endian words of a raw 256-bit answer, stored at `a`. -/
structure RawAt (s : MachineState) (a : Word) (r : BitVec 256) : Prop where
  w0 : s.getMem a = r.extractLsb' 0 64
  w1 : s.getMem (a + 8) = r.extractLsb' 64 64
  w2 : s.getMem (a + 16) = r.extractLsb' 128 64
  w3 : s.getMem (a + 24) = r.extractLsb' 192 64

/-- The codeword index of round `ri` (R2a's decoded H_MSG). -/
def cwAt (dec : R2a.BgsCode.HMsgDecoded) (ri : Fin 8) : Nat :=
  if h : ri.val < 7 then (dec.cws6 ⟨ri.val, h⟩).val else dec.cw7.val

end ShrincsGolfCandidate.V3.R2aVerifyCommon
