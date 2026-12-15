import ShrincsGolfCandidate.Match.Machine.TreeColdTrace

set_option Elab.async false

/-!
# Guest-VM `ht_leaf` Proofs (`TreeColdLeaf.lean`)

Provides `GuestRun` specifications for cold guest `CODE_SG_ht_leaf` (`SG_PC_ht_leaf = 0x2188`):
- `guest_ht_leaf_low`: layers `l < 3`, inactive leaf (`htLeafM l tree lf cs false`): stages the three ends
- `guest_ht_leaf_sparse`: layer `3` (`Sparse.leafM lf cs`, checkpoints `SparseAt.addr lf c 0..6`, staged ends)
-/

namespace ShrincsGolfCandidate.S2769.Machine.TreeCold

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeaf foldChainM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap
open ShrincsGolfCandidate.S2769.Machine.Open3
open ShrincsGolfCandidate.S2795.Machine.TreeT (Saved leafSave leafAll leafFrame below_sp memOut_trans)
open FtsOwn

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

-- NATFIELD-VAR
variable [hFN : Fact NatField]
include hFN

private abbrev lfP (i : Nat) : Word := SG_PC_ht_leaf + W (4 * i)
private abbrev lfC (i n : Nat) : List (BitVec 32) := (CODE_SG_ht_leaf.drop i).take n

private theorem lfBlock {i n : Nat} {r : Result} (b : symRun {} (lfC i n) (lfP i) 60 = some r)
    (len : i + n ≤ CODE_SG_ht_leaf.length) (s : MachineState) (hp : s.pc = lfP i) (h : r.obligsSafe s)
    (hc : symRunConstSafe {} (lfC i n) (lfP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (lfP i) (lfC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound b (CodeAt.sub codeAt_SG_ht_leaf i n len) s hp h hc hcold

private theorem lfBlockNA {i n : Nat} {r : Result} (b : symRun { noAlias := true } (lfC i n) (lfP i) 60 = some r)
    (len : i + n ≤ CODE_SG_ht_leaf.length) (s : MachineState) (hp : s.pc = lfP i) (h : r.obligsSafe s)
    (hc : symRunConstSafe { noAlias := true } (lfC i n) (lfP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (lfP i) (lfC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound b (CodeAt.sub codeAt_SG_ht_leaf i n len) s hp h hc hcold

shrincs_block lfProlSym  := symRun { noAlias := true } (lfC 0 22) (lfP 0) 60
shrincs_block lfZeroSym  := symRun {} (lfC 22 3) (lfP 22) 60
shrincs_block lfStartSym := symRun {} (lfC 25 1) (lfP 25) 60
shrincs_block lfArgSym   := symRun {} (lfC 26 8) (lfP 26) 60
shrincs_block lfHdrSym   := symRun {} (lfC 34 6) (lfP 34) 60
shrincs_block lfGSym     := symRun {} (lfC 65 5) (lfP 65) 60
shrincs_block lfStoreSym := symRun {} (lfC 70 10) (lfP 70) 60
shrincs_block lfFoldSym  := symRun {} (lfC 80 2) (lfP 80) 60
shrincs_block lfRSym     := symRun {} (lfC 82 5) (lfP 82) 60
shrincs_block lfUSym     := symRun {} (lfC 87 10) (lfP 87) 60
shrincs_block lfExitSym  := symRun {} (lfC 97 12) (lfP 97) 60

/-- Ours: the opened-slot range of chain `c` (always empty here: the inactive leaf has `sv = 0`). -/
private def slotR (sv c : Nat) : Nat × Nat := if sv = 0 then (0, 0) else (sv + 32 * c, sv + 32 * c + 32)


/-! ### Path-invariant helpers (local copies of `SignTopInv`/`SignFacts` lemmas, over `PathInv`, so this file does
not import the hypertree/scheme proofs) -/

private theorem lv_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : PathInv Q (pure a : OracleComp HashSpec α) := h
private theorem lv_query {Q : BitVec 256 → Prop} (q : Query) (h : ∀ v, Q v) : PathInv Q (hQuery q) := h
private theorem lv_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {oa : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (h : PathInv P oa) (hf : ∀ a, P a → PathInv Q (f a)) : PathInv Q (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rw [pure_bind]; exact hf a h
  | query_bind q k ih => rw [bind_assoc]; exact fun v => ih v (h v)
private theorem lv_mono {α : Type} {P Q : α → Prop} {oa : OracleComp HashSpec α} (h : PathInv P oa) (hPQ : ∀ a, P a → Q a) :
    PathInv Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact hPQ a h
  | query_bind q k ih => exact fun v => ih v (h v)
private theorem lv_seq {α : Type} {f : Nat → OracleComp HashSpec α} {P : Nat → α → Prop} (d : α) : ∀ n i,
    (∀ j, i ≤ j → j < i + n → PathInv (P j) (f j)) →
    PathInv (fun r => r.length = n ∧ ∀ j < n, P (i + j) (r.getD j d)) (seqM f n i)
  | 0, _, _ => lv_pure ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, i, h => by
    refine lv_bind (h i le_rfl (by omega)) fun a ha => lv_bind (lv_seq d n (i + 1) fun j h1 h2 => h j (by omega) (by omega))
      fun as has => lv_pure ⟨by simp [has.1], ?_⟩
    intro j hj
    cases j with
    | zero => simpa using ha
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using has.2 j (by omega)
private theorem mem_getD' {α : Type} {l : List α} {x d : α} (h : x ∈ l) : ∃ i < l.length, l.getD i d = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨i, hi, (List.getElem_eq_getD d).symm⟩
private theorem lv_seq' {α : Type} {f : Nat → OracleComp HashSpec α} {P : α → Prop} (d : α) (n i : Nat)
    (h : ∀ j, PathInv P (f j)) : PathInv (fun r => r.length = n ∧ ∀ x ∈ r, P x) (seqM f n i) :=
  lv_mono (lv_seq (P := fun _ => P) d n i fun j _ _ => h j) fun r hr => ⟨hr.1, fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_getD' (d := d) hx; exact hr.2 j (hr.1 ▸ hj)⟩
private theorem chainNode_in (a : BitVec 256) : InChain (chainNodeOf a) := by
  change InChain (chainNodeOf a)
  have := (a.extractLsb' 0 121).isLt
  unfold InChain CHAIN_RADIX chainNodeOf HI_A
  rw [BitVec.toNat_ofNat]
  omega
private theorem htChain_in (l tree lf ch : Nat) : ∀ n st nd, InChain nd → PathInv InChain (htChainM l tree lf ch st n nd)
  | 0, _, _, h => lv_pure h
  | n + 1, st, _, _ => lv_bind (lv_query _ fun _ => trivial) fun a _ => htChain_in l tree lf ch n (st + 1) _ (chainNode_in a)
private theorem foldChain_in (l tree lf ch : Nat) (es : List Node) : ∀ n st nd, InChain nd →
    PathInv InChain (foldChainM l tree lf ch es st n nd)
  | 0, _, _, h => lv_pure h
  | n + 1, st, _, _ => lv_bind (lv_query _ fun _ => trivial) fun a _ => foldChain_in l tree lf ch es n (st + 1) _ (chainNode_in a)
private theorem zero_chain : InChain 0 := by decide
private theorem start_in (co : List Nat) (lf ch : Nat) : InChain (startOf co lf ch) := by
  have e : ∀ x cs, polyAt x cs < P_F := fun x cs => by
    cases cs
    · rw [polyAt]; decide
    · exact Nat.mod_lt _ (by decide)
  unfold InChain startOf; rw [BitVec.toNat_ofNat]
  exact ((Nat.mod_le _ _).trans_lt (e _ _)).trans (by decide)
private theorem getD_in {P : Node → Prop} (h0 : P 0) {L : List Node} (hL : ∀ x ∈ L, P x) (i : Nat) : P (L.getD i 0) := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hL _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact h0

/-! ### Generic `GuestRun` combinators -/

theorem guestRun_ghost {α γ : Type} (g0 : γ) {s : MachineState} {p : OracleComp HashSpec (α × γ)}
    {K B : Nat} {P : MachineState → α → Prop}
    (h : GuestRun s (Prod.fst <$> p) K B P) :
    GuestRun s p K B (fun t x => P t x.1) := fun h0 hm0 =>
  S2795.Machine.TreeT.simRun_ghost g0 (h h0 hm0)

theorem guestRun_map {α β : Type} {s : MachineState} {p : OracleComp HashSpec α}
    {K B : Nat} {P : MachineState → α → Prop} (f : α → β)
    (h : GuestRun s p K B P) :
    GuestRun s (f <$> p) K B (fun t b => ∃ a, P t a ∧ b = f a) := fun h0 hm0 =>
  ((h h0 hm0).map f).conseq le_rfl fun _ _ _ ⟨a, ⟨g', hm', hp, hcy, hbl⟩, hfa⟩ _ =>
    ⟨g', hm', ⟨a, hp, hfa⟩, hcy, hbl⟩

theorem guestRun_inv {α : Type} {s : MachineState} {p : OracleComp HashSpec α}
    {K B : Nat} {P : MachineState → α → Prop} {Q : α → Prop}
    (h : GuestRun s p K B P) (hq : PathInv Q p) :
    GuestRun s p K B (fun t a => P t a ∧ Q a) := fun h0 hm0 =>
  ((h h0 hm0).inv hq).conseq le_rfl fun _ _ _ ⟨⟨g', hm', hp, hcy, hbl⟩, ha⟩ _ =>
    ⟨g', hm', ⟨hp, ha⟩, hcy, hbl⟩

theorem guestRun_seq_from {α : Type} {f : Nat → OracleComp HashSpec α} {K B : Nat}
    (Inv : Nat → List α → MachineState → Prop) (n : Nat)
    (h : ∀ i as u, i < n → as.length = i → Inv i as u → GuestRun u (f i) K B fun t a => Inv (i + 1) (as ++ [a]) t) :
    ∀ m i as u, i + m = n → as.length = i → Inv i as u →
      GuestRun u (seqM f m i) (m * K) (m * B) fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t := by
  intro m
  induction m with
  | zero =>
    intro i as u hi hl hI; obtain rfl : i = n := by omega
    simp only [Nat.zero_mul]; exact GuestRun.ret (by simpa using ⟨hl, hI⟩)
  | succ m ih =>
    intro i as u hi hl hI
    have h1 := GuestRun.bind (h i as u (by omega) hl hI)
      (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs)) (K' := m * K) (B' := m * B)
      (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t a ha => by
        have h2 := GuestRun.bind (ih (i + 1) (as ++ [a]) t (by omega) (by simp [hl]) ha)
          (f := fun bs => pure (a :: bs)) (K' := 0) (B' := 0)
          (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t bs hb =>
            GuestRun.ret (by simpa using hb)
        simpa only [Nat.add_zero] using h2
    exact h1.mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) fun _ _ h => h

theorem guestRun_seq_first {α : Type} {f : Nat → OracleComp HashSpec α} {K0 K B : Nat}
    (Inv : Nat → List α → MachineState → Prop) (n m i : Nat) (as : List α) (s : MachineState)
    (hi : i + (m + 1) = n) (hlen : as.length = i)
    (h0 : GuestRun s (f i) K0 B fun t a => Inv (i + 1) (as ++ [a]) t)
    (h : ∀ j bs u, i < j → j < n → bs.length = j → Inv j bs u → GuestRun u (f j) K B fun t a => Inv (j + 1) (bs ++ [a]) t) :
    GuestRun s (seqM f (m + 1) i) (K0 + m * K) ((m + 1) * B) fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t := by
  have htail := guestRun_seq_from (Inv := fun j bs u => i < j ∧ Inv j bs u) (K := K) (B := B) n
    (fun j bs u hj hbl ⟨hgt, hI⟩ => (h j bs u hgt hj hbl hI).mono le_rfl le_rfl fun _ _ h' => ⟨by omega, h'⟩)
  have h1 := GuestRun.bind h0
    (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs)) (K' := m * K) (B' := m * B)
    (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t a ha => by
      have h2 := GuestRun.bind (htail m (i + 1) (as ++ [a]) t (by omega) (by simp [hlen]) ⟨by omega, ha⟩)
        (f := fun bs => pure (a :: bs)) (K' := 0) (B' := 0)
        (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t bs ⟨hbl, _, hI⟩ =>
          GuestRun.ret ⟨by simp at hbl ⊢; omega, by simpa using hI⟩
      simpa only [Nat.add_zero] using h2
  exact h1.mono le_rfl (by rw [Nat.succ_mul]; omega) fun _ _ h => h

/-! ### Prologue & zero loop (`+0..25`, 167 cold steps) -/

private theorem lf_zero_run : ∀ k (s : MachineState), k < 48 →
    s.pc = lfP 22 → s.getReg .x5 = W (0x1600 + 8 * (47 - k)) → s.getReg .x6 = 0x1780#64 →
    (∀ n, 0x1600 ≤ n → n < 0x1600 + 8 * (47 - k) → n % 8 = 0 → s.getMem (W n) = 0#64) →
    ∃ t, ColdSteps s (3 * (k + 1)) (3 * (k + 1)) t ∧ t.pc = lfP 25 ∧
      RegsPreserved [.x5] s t ∧ MemEqOutside [(0x1600, 0x1780)] s t ∧
      (∀ n, 0x1600 ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (W n) = 0#64) := by
  intro k
  induction k with
  | zero =>
    intro s _ hpc h5 h6 hz
    have h1 : ColdSteps s 3 3 (lfZeroSym.res.toState s) :=
      lfBlock lfZeroSym (by decide) s hpc (by
        ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, lfZeroSym.res, h5, W]; decide)
    let u := lfZeroSym.res.toState s
    have hpc' : u.pc = lfP 25 := by ev [u, lfZeroSym.res, h5, h6, W]; decide
    have hmem : MemEqOutside [(0x1600, 0x1780)] s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha _ List.mem_cons_self
      simp only [lfZeroSym.res, List.mem_singleton] at hkv
      subst hkv; rintro rfl; simp only [Addr.eval, E.eval, h5, W, BitVec.add_zero, BitVec.toNat_ofNat] at h0; omega
    refine ⟨u, h1, hpc', SymState.regsPreserved rfl s _, hmem, fun n h1n h2n h8n => ?_⟩
    by_cases hlt : n < 0x1778
    · have hne : W n ≠ W 0x1778 := by rw [ne_eq, W, W, ofNat_inj (by omega) (by omega)]; omega
      simp only [u, Result.toState_getMem, lfZeroSym.res, memEval, Addr.eval, E.eval, h5, W, BitVec.add_zero, if_neg hne]
      exact hz n h1n (by omega) h8n
    · obtain rfl : n = 0x1778 := by omega
      simp only [u, Result.toState_getMem, lfZeroSym.res, memEval, Addr.eval, E.eval, h5, W, BitVec.add_zero]
      simp
  | succ k ih =>
    intro s hk hpc h5 h6 hz
    have h1 : ColdSteps s 3 3 (lfZeroSym.res.toState s) :=
      lfBlock lfZeroSym (by decide) s hpc (by
        ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, lfZeroSym.res, h5, W, BitVec.add_zero,
            bv_ofNat_toNat_of_lt (by omega : 0x1600 + 8 * (47 - (k + 1)) < 2 ^ 64)]
        exact safe8 (by omega) (by omega) (Or.inl (by omega)))
    let u := lfZeroSym.res.toState s
    have h5' : u.getReg .x5 = W (0x1600 + 8 * (47 - k)) := by
      ev [u, lfZeroSym.res, h5, W, bv_ofNat_add]; congr 1; omega
    have h6' : u.getReg .x6 = 0x1780#64 := h6
    have hult : (W (0x1600 + 8 * (47 - k))).ult 0x1780#64 = true := by
      rw [bv_ult_eq, W, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
    have hpc' : u.pc = lfP 22 := by
      have hsum : W (0x1600 + 8 * (47 - (k + 1))) + 8#64 = W (0x1600 + 8 * (47 - k)) := by
        rw [W, bv_ofNat_add]; congr 1; omega
      ev [u, lfZeroSym.res, h5, h6, hsum, hult]; decide
    have hmem1 : MemEqOutside [(0x1600, 0x1780)] s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha _ List.mem_cons_self
      simp only [lfZeroSym.res, List.mem_singleton] at hkv
      subst hkv; rintro rfl; simp only [Addr.eval, E.eval, h5, W, BitVec.add_zero, BitVec.toNat_ofNat] at h0; omega
    have hz' : ∀ n, 0x1600 ≤ n → n < 0x1600 + 8 * (47 - k) → n % 8 = 0 → u.getMem (W n) = 0#64 := fun n h1n h2n h8n => by
      by_cases hlt : n < 0x1600 + 8 * (47 - (k + 1))
      · have hne : W n ≠ W (0x1600 + 8 * (47 - (k + 1))) := by
          rw [ne_eq, W, W, ofNat_inj (by omega) (by omega)]; omega
        simp only [u, Result.toState_getMem, lfZeroSym.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero, if_neg hne]
        exact hz n h1n hlt h8n
      · obtain rfl : n = 0x1600 + 8 * (47 - (k + 1)) := by omega
        simp only [u, Result.toState_getMem, lfZeroSym.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero, if_true]
    obtain ⟨t, ht, hpt, hrt, hmt, hzt⟩ := ih u (by omega) hpc' h5' h6' hz'
    exact ⟨t, PSteps.of_eq (h1.trans ht) (by omega) (by omega), hpt,
      (SymState.regsPreserved (clob := [.x5]) rfl s _).trans hrt (by decide) (by decide),
      hmem1.trans hmt, hzt⟩

private theorem lf_prol {F l tree lf sv : Nat} {cb : Word} (s : MachineState)
    (hpc : s.pc = SG_PC_ht_leaf) (hsp : s.getReg .x2 = W (F + 128))
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (ha0 : s.getReg .x10 = W l) (ha1 : s.getReg .x11 = W tree) (ha2 : s.getReg .x12 = W lf)
    (ha3 : s.getReg .x13 = W sv) (ha4 : s.getReg .x14 = W (htL l)) (ha5 : s.getReg .x15 = W (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    ∃ t, ColdSteps s 167 167 t ∧ t.pc = lfP 26 ∧
      TreeT.LeafRegs t F l tree lf sv cb 0 ∧ t.getReg .x24 = 0#64 ∧
      RegsPreserved leafAll s t ∧ MemEqOutside [(0x1600, 0x1780), (F, F + 104)] s t ∧
      Saved leafSave F s t ∧
      (∀ n, 0x1600 ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (W n) = 0#64) := by
  obtain ⟨e0, e8, e16, e24, e32, e40, e48, e56, e72, e96⟩ := leafFrame F
  have h1 : ColdSteps s 22 22 (lfProlSym.res.toState s) :=
    lfBlockNA lfProlSym (by decide) s (hpc.trans (by decide)) (by
      ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, lfProlSym.res, hsp, W,
          e0, e8, e16, e24, e32, e40, e48, e56, e72, e96]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega)))
  let u1 := lfProlSym.res.toState s
  have hmem1 : MemEqOutside [(F, F + 104)] s u1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha _ List.mem_cons_self
    simp only [lfProlSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval, E.eval, hsp, W, e0, e8, e16, e24, e32, e40, e48, e56, e72, e96, BitVec.toNat_ofNat] at h0 <;> omega
  have hsaved1 : Saved leafSave F s u1 := by
    intro p hp
    simp only [leafSave, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      simp only [u1, Result.toState_getMem, lfProlSym.res, memEval, Addr.eval, E.eval, hsp, W,
        e0, e8, e16, e24, e32, e40, e48, e56, e72, e96]
      memw)
  obtain ⟨u2, h2, hpc2, hr2, hm2, hz2⟩ := lf_zero_run 47 u1 (by decide) rfl rfl rfl (fun _ _ h => by omega)
  have h3 : ColdSteps u2 1 1 (lfStartSym.res.toState u2) := lfBlock lfStartSym (by decide) u2 hpc2 trivial
  let t := lfStartSym.res.toState u2
  have hhr1 : RegsPreserved leafAll s u1 := (SymState.regsPreserved (clob := [.x2, .x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24]) rfl s _).mono (by decide)
  have hhr : RegsPreserved leafAll s t :=
    (hhr1.trans hr2 (c := leafAll) (fun _ h => h) (by decide)).trans
      (SymState.regsPreserved (clob := [.x27]) rfl u2 _) (fun _ h => h) (by decide)
  have hmt : MemEqOutside [(0x1600, 0x1780), (F, F + 104)] s t := fun a ha => by
    have h1a := ha (0x1600, 0x1780) (by simp)
    have h2a := ha (F, F + 104) (by simp)
    change u2.getMem a = _
    rw [hm2 a (by simp [h1a]), hmem1 a (by simp [h2a])]
  have hsaved : Saved leafSave F s t := fun p hp => by
    have hlt : p.2 < 104 := by revert p; decide
    change u2.getMem (W (F + p.2)) = _
    rw [hm2 _ (by simp only [List.forall_mem_singleton, W, BitVec.toNat_ofNat]; unfold VM_HI at hFlo; omega)]
    exact hsaved1 p hp
  have hr23 : RegsPreserved [.x5, .x27] u1 t :=
    hr2.trans (SymState.regsPreserved (clob := [.x27]) rfl u2 _) (by decide) (by decide)
  refine ⟨t, PSteps.of_eq ((h1.trans h2).trans h3) (by decide) (by decide), rfl,
    ⟨(hr23 _ (by decide)).trans (by ev [u1, lfProlSym.res, hsp, W, e0, Nat.add_zero]),
     (hr23 _ (by decide)).trans ha0, (hr23 _ (by decide)).trans ha1,
     (hr23 _ (by decide)).trans ha2, (hr23 _ (by decide)).trans ha3,
     (hr23 _ (by decide)).trans ha4, (hr23 _ (by decide)).trans ha5,
     (hr23 _ (by decide)).trans ha6, rfl⟩,
    (hr23 _ (by decide)).trans rfl, hhr, hmt, hsaved, hz2⟩

/-! ### Shared Leaf Invariant (`ColdLeafInv`) & Shared Leaf Tail (`lf_tail`) -/

private structure ColdLeafInv (F l tree lf sv : Nat) (cb : Word) (s : MachineState)
    (extraR : List (Nat × Nat)) (i : Nat) (xs : List (Node × Node)) (t : MachineState) : Prop where
  pc : t.pc = if i < htL l then lfP 26 else lfP 80
  regs : TreeT.LeafRegs t F l tree lf sv cb i
  len : xs.length = i
  hi : t.getReg .x24 = W (hiMaskOf (xs.map Prod.fst))
  keep : RegsPreserved leafAll s t
  mem : MemEqOutside (extraR ++ [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), TreeT.saveR sv l, (F - 32, F + 128)]) s t
  saved : Saved leafSave F s t
  ends : ∀ j < i, t.getMem (W (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0).1 ∧ t.getMem (W (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0).1
  zero : ∀ n, 0x1610 + 16 * i ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (W n) = 0#64
  pair : foldA l < i → PairBlk t l tree ((xs.map Prod.fst).take (foldA l))

private theorem ColdLeafInv.pre {F l tree lf sv : Nat} {cb : Word} {s : MachineState} {extraR : List (Nat × Nat)}
    {i : Nat} {xs : List (Node × Node)} {t : MachineState} (hl : l < 4)
    (I : ColdLeafInv F l tree lf sv cb s extraR i xs t) : TreeT.FoldPre t l tree i ((xs.map Prod.fst).take (foldA l)) := fun hi => by
  obtain ⟨hL1, hL2, -, -, hA, hM⟩ := TreeT.htL_bd hl
  have hlen := I.len
  refine ⟨by rw [List.length_take, List.length_map]; omega, ?_⟩
  split_ifs with h
  · have e : (xs.map Prod.fst).take (foldA l) = xs.map Prod.fst := List.take_of_length_le (by rw [List.length_map]; omega)
    rw [e]
    refine ⟨fun j hj => ?_, I.hi⟩
    by_cases h1 : j < i
    · have g : (xs.map Prod.fst).getD j 0 = (xs.getD j 0).1 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
      rw [g]; exact I.ends j h1
    · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), show nodeLo0 0 = 0#64 from rfl, show nodeLo1 0 = 0#64 from rfl]
      have : htL l % 21 ≤ 1 := by omega
      exact ⟨I.zero _ (by omega) (by omega) (by omega), I.zero _ (by omega) (by omega) (by omega)⟩
  · exact I.pair (by omega)

/-! ### Shared tail (`+80..108`, PR 898): `fold_buf`, staging of the three absorbing ends, return

PR 898 drops the leaf query and the doubled leaf: `ht_leaf` copies the three absorbing ends (16 bytes + top bit each)
to `0x70000 + 96 * lf`; the search hashes the leaf lazily with its nonce. -/

/-- One round of the staging loop (`+87..96`): copy end `j` from `a + 16` to slot `b`. -/
private theorem lf_copy_one (s : MachineState) (hpc : s.pc = lfP 87)
    (a b j m : Nat) (ha : a % 8 = 0) (ha' : a < 0x1800) (hb : b % 8 = 0) (hb0 : 0x70000 ≤ b) (hb' : b ≤ 0x87400)
    (hj : j < 3) (hm : m < 8)
    (x10 : s.getReg .x10 = W a) (x11 : s.getReg .x11 = W b)
    (x12 : s.getReg .x12 = W (b + 96 - 32 * j)) (x24 : s.getReg .x24 = W m) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = (if j + 1 < 3 then lfP 87 else lfP 97) ∧
      RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(b, b + 32)] s t ∧
      t.getReg .x10 = W (a + 16) ∧ t.getReg .x11 = W (b + 32) ∧
      t.getReg .x12 = s.getReg .x12 ∧ t.getReg .x24 = W (m / 2) ∧
      t.getMem (W b) = s.getMem (W (a + 16)) ∧
      t.getMem (W b + 8#64) = s.getMem (W (a + 24)) ∧
      t.getMem (W b + 16#64) = W (m % 2) := by
  have e1 : (W a + 16#64 : Word) = W (a + 16) := (BitVec.ofNat_add _ _).symm
  have e2 : (W a + 24#64 : Word) = W (a + 24) := (BitVec.ofNat_add _ _).symm
  have e3 : (W b + 32#64 : Word) = W (b + 32) := (BitVec.ofNat_add _ _).symm
  have e4 : W m &&& 1#64 = W (m % 2) := by interval_cases m <;> decide
  have e5 : W m >>> ((1#64 : Word).toNat % 64) = W (m / 2) := by interval_cases m <;> decide
  have st : ColdSteps s 10 10 (lfUSym.res.toState s) :=
    lfBlock lfUSym (by decide) s hpc (by
      simp only [Result.obligsSafe, lfUSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, x10, x11,
        BitVec.add_zero, e1, e2, bv_ofNat_add]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact safe8 (by omega) (by omega) (Or.inl (by omega)))
  refine ⟨_, st, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, lfUSym.res, E.eval, CmpOp.eval, BinOp.eval, x11, x12, e3]
    have h : (W (b + 32)).ult (W (b + 96 - 32 * j)) = decide (j + 1 < 3) := by
      rw [VfCommonHelpers.bv_ult_eq, W, W, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_decide.mpr (by omega)
    rw [h]
    by_cases h0 : j + 1 < 3 <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> decide
  · apply SymState.memEqOutside s _
    intro kv hkv a' ha'
    simp only [lfUSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have hh := ha' _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, x11, BitVec.add_zero] <;> rintro rfl <;> natw at hh <;> omega
  · simp only [Result.toState_getReg, lfUSym.res, RegFile.get, E.eval, BinOp.eval, x10, e1]
  · simp only [Result.toState_getReg, lfUSym.res, RegFile.get, E.eval, BinOp.eval, x11, e3]
  · simp only [Result.toState_getReg, lfUSym.res, RegFile.get, E.eval, BinOp.eval, x24, e5]
  all_goals
    simp only [Result.toState_getMem, lfUSym.res, memEval, Addr.eval, E.eval, BinOp.eval, x10, x11, x24, e1, e2, e4,
      BitVec.add_zero]
    memw

/-- The staging loop: `j` rounds copy ends `0..j-1` to `b + 32 * i` (cold copy of PR 898's `copy_ends`). -/
private theorem lf_copy (s : MachineState) (a b : Nat) (ys : List Node) (hlen : ys.length = 3)
    (ha : a % 8 = 0) (ha' : a + 64 ≤ 0x1800) (hb : b % 8 = 0) (hb0 : 0x70000 ≤ b) (hb' : b + 96 ≤ 0x87400)
    (src : ∀ i < 3, s.getMem (W (a + 16 * i + 16)) = nodeLo0 (ys.getD i 0) ∧
        s.getMem (W (a + 16 * i + 24)) = nodeLo1 (ys.getD i 0))
    (pc : s.pc = lfP 87) (x10 : s.getReg .x10 = W a)
    (x11 : s.getReg .x11 = W b) (x12 : s.getReg .x12 = W (b + 96))
    (x24 : s.getReg .x24 = W (hiMaskOf ys)) :
    ∀ j ≤ 3, ∃ t, ColdSteps s (10 * j) (10 * j) t ∧
      t.pc = (if j < 3 then lfP 87 else lfP 97) ∧
      RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(b, b + 32 * j)] s t ∧
      t.getReg .x10 = W (a + 16 * j) ∧ t.getReg .x11 = W (b + 32 * j) ∧
      t.getReg .x12 = W (b + 96) ∧ t.getReg .x24 = W (hiMaskOf ys / 2 ^ j) ∧
      ∀ i < j, NodeAt t (W (b + 32 * i)) (ys.getD i 0) := by
  intro j hj
  induction j with
  | zero =>
    exact ⟨s, PSteps.refl s, pc, fun _ _ => rfl, fun _ _ => rfl, x10, x11, x12, by simpa using x24,
      fun i h => absurd h (by omega)⟩
  | succ j ih =>
    obtain ⟨u, st, up, ur, um, u10, u11, u12, u24, slots⟩ := ih (by omega)
    rw [if_pos (by omega)] at up
    have hm := hiMaskOf_lt_pow ys
    rw [hlen] at hm
    obtain ⟨t, st', tp, tr, tm, t10, t11, t12, t24, g0, g8, g16⟩ :=
      lf_copy_one u up (a + 16 * j) (b + 32 * j) j (hiMaskOf ys / 2 ^ j)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        ((Nat.div_le_self _ _).trans_lt hm) u10 u11 (by rw [u12]; congr 1; omega) u24
    refine ⟨t, PSteps.of_eq (st.trans st') (by omega) (by omega), ?_,
      ur.trans tr (fun _ h => h) (fun _ h => h), memOut_trans um tm (by mout) (by mout),
      t10.trans (congrArg W (by omega)), t11.trans (congrArg W (by omega)), t12.trans u12, ?_, ?_⟩
    · exact tp
    · rw [t24, Nat.div_div_eq_div_mul, pow_succ]
    · intro i hi
      by_cases he : i = j
      · subst i
        have hsrc := src j (by omega)
        have hhi := hiMaskOf_bit ys (i := j) (by omega)
        rw [← List.getD_eq_getElem ys 0 (show j < ys.length by omega)] at hhi
        refine ⟨g0.trans ((um _ ?_).trans hsrc.1), g8.trans ((um _ ?_).trans hsrc.2), g16.trans (congrArg _ hhi)⟩ <;>
          simp only [List.forall_mem_singleton] <;> natw <;> omega
      · exact (slots i (by omega)).of_memEqOutside tm
          (by simp only [List.forall_mem_singleton]; natw; omega)
          (by simp only [List.forall_mem_singleton]; natw; omega)
          (by simp only [List.forall_mem_singleton]; natw; omega)

set_option maxRecDepth 200000 in
/-- Shared tail (`+80..108`): `fold_buf`, stage the three absorbing ends, restore 10 registers and return. 56 cold
    steps, no query (PR 898). -/
private theorem lf_tail {F l tree lf sv : Nat} {cb : Word} {extraR : List (Nat × Nat)}
    (s : MachineState) (hl : l < 4) (hlf : lf < htN l)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hsp : s.getReg .x2 = W (F + 128))
    (xs : List (Node × Node)) (t : MachineState)
    (I : ColdLeafInv F l tree lf sv cb s extraR (htL l) xs t) :
    ∃ u c, 56 ≤ c ∧ c ≤ 66 ∧ ColdSteps t 56 c u ∧
      u.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s u ∧
      MemEqOutside (extraR ++ [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), TreeT.saveR sv l,
        (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), (F - 32, F + 128)]) s u ∧
      MemEqOutside [(0x70000 + 96 * lf, 0x70000 + 96 * lf + 96)] t u ∧
      TreeT.staged u lf ((xs.drop (foldA l)).map Prod.fst) := by
  obtain ⟨hL1, hL2, _, _, hA, _⟩ := TreeT.htL_bd hl
  have hroom : 0x70000 + 96 * htN l ≤ 0x87400 := (staging_room.1 l hl).1
  have hN := TreeT.htN_bd hl
  have hlen := I.len
  let ys := (xs.drop (foldA l)).map Prod.fst
  have hld : ys.length = 3 := by simp only [ys, List.length_map, List.length_drop]; omega
  have hpc0 : t.pc = lfP 80 := by rw [I.pc, if_neg (by omega)]
  have st1 : ColdSteps t 2 2 (lfFoldSym.res.toState t) := lfBlock lfFoldSym (by decide) t hpc0 trivial
  let u1 := lfFoldSym.res.toState t
  have hu1_10 : u1.getReg .x10 = W (htL l) := I.regs.r20
  obtain ⟨u2, st2, hpc2, hu2_10, hu2_24, hr2, hm2⟩ := cold_fold_buf u1 (htL l) rfl (by omega) hL2 hu1_10
  have hu2_pc : u2.pc = lfP 82 := hpc2.trans (by change (lfP 82) &&& ~~~1#64 = _; decide)
  have hu2_18 : u2.getReg .x18 = W lf := (hr2 _ (by decide)).trans I.regs.r18
  have hr_t_u2 : RegsPreserved [.x1, .x5, .x6, .x10, .x24] t u2 :=
    ((SymState.regsPreserved (clob := [.x1, .x10]) rfl t _).trans hr2 (by decide) (by decide))
  -- the top three bits of the end mask
  have h24 : u2.getReg .x24 = W (hiMaskOf ys) := by
    have hu1_24 : u1.getReg .x24 = t.getReg .x24 := rfl
    rw [hu2_24, hu1_24, I.hi]
    have e := TreeT.hiMaskOf_append ((xs.take (foldA l)).map Prod.fst) ys
    have hlt := hiMaskOf_lt_pow ((xs.take (foldA l)).map Prod.fst)
    have hall := hiMaskOf_lt_pow (xs.map Prod.fst)
    have hhm : hiMaskOf ys < 2 ^ 24 :=
      lt_of_lt_of_le (hiMaskOf_lt_pow _) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [← List.map_append, List.take_append_drop] at e
    rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)] at e hlt
    rw [List.length_map] at hall
    have h64 : hiMaskOf (xs.map Prod.fst) < 2 ^ 64 := hall.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show htL l - 3 = foldA l by omega]
    apply BitVec.eq_of_toNat_eq
    rw [W, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64,
      Nat.mod_eq_of_lt (hhm.trans (by decide)), Nat.shiftRight_eq_div_pow, e,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
  -- staging addresses (`+82..86`)
  have st3 := lfBlock lfRSym (by decide) u2 hu2_pc trivial
  let u3 := lfRSym.res.toState u2
  have e : (0x70000#64 : Word) + W lf * 96#64 = W (0x70000 + 96 * lf) := by
    rw [W, W, Nat.mul_comm, BitVec.ofNat_add, BitVec.ofNat_mul]
  have hu3_10 : u3.getReg .x10 = W (0x15d0 + 16 * htL l) := hu2_10
  have hu3_24 : u3.getReg .x24 = W (hiMaskOf ys) := h24
  have hu3_11 : u3.getReg .x11 = W (0x70000 + 96 * lf) := by
    simp only [u3, Result.toState_getReg, lfRSym.res, RegFile.get, E.eval, BinOp.eval, hu2_18]
    apply BitVec.eq_of_toNat_eq
    simp only [W, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hu3_12 : u3.getReg .x12 = W (0x70000 + 96 * lf + 96) := by
    simp only [u3, Result.toState_getReg, lfRSym.res, RegFile.get, E.eval, BinOp.eval, hu2_18]
    apply BitVec.eq_of_toNat_eq
    simp only [W, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hr_u2_u3 : RegsPreserved [.x11, .x12] u2 u3 := SymState.regsPreserved rfl u2 _
  have hm_u2_u3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have src : ∀ i < 3, u3.getMem (W (0x15d0 + 16 * htL l + 16 * i + 16)) = nodeLo0 (ys.getD i 0) ∧
      u3.getMem (W (0x15d0 + 16 * htL l + 16 * i + 24)) = nodeLo1 (ys.getD i 0) := by
    intro i hi
    have e' : ys.getD i 0 = (xs.getD (foldA l + i) 0).1 := by
      simp only [ys]
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_drop]; omega), List.getElem_map,
        List.getElem_drop, List.getD_eq_getElem _ _ (by omega)]
    rw [hm_u2_u3, hm_u2_u3, hm2, hm2, e', show 0x15d0 + 16 * htL l + 16 * i + 16 = 0x1610 + 16 * (foldA l + i) by omega,
      show 0x15d0 + 16 * htL l + 16 * i + 24 = 0x1618 + 16 * (foldA l + i) by omega]
    exact I.ends _ (by omega)
  obtain ⟨u4, st4, p4, r4, m4, _, _, _, _, slots⟩ :=
    lf_copy u3 _ _ ys hld (by omega) (by omega) (by omega) (by omega) (by omega) src rfl hu3_10 hu3_11 hu3_12 hu3_24 3 le_rfl
  rw [if_neg (by omega)] at p4
  -- restore and return (`+97..108`)
  have hu4_sp : u4.getReg .x2 = W F :=
    (r4 _ (by decide)).trans ((hr_u2_u3 _ (by decide)).trans ((hr_t_u2 _ (by decide)).trans I.regs.r2))
  have st5 : ColdSteps u4 12 12 (lfExitSym.res.toState u4) :=
    lfBlock lfExitSym (by decide) u4 p4 (by
      ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, lfExitSym.res, hu4_sp, W, bv_ofNat_add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega)))
  let u5 := lfExitSym.res.toState u4
  have hm45 : ∀ a, u5.getMem a = u4.getMem a := fun a => by
    simp only [u5, Result.toState_getMem, lfExitSym.res, memEval]
  have hm_t_u4 : MemEqOutside [(0x70000 + 96 * lf, 0x70000 + 96 * lf + 96)] t u4 := fun a ha => by
    rw [m4 a (by simpa using ha), hm_u2_u3, hm2]; rfl
  have hm_t_u5 : MemEqOutside [(0x70000 + 96 * lf, 0x70000 + 96 * lf + 96)] t u5 := fun a ha => by
    rw [hm45 a]; exact hm_t_u4 a ha
  have hsaved4 : Saved leafSave F s u4 := fun p hp => by
    have hlt : p.2 < 104 := by revert p; decide
    rw [hm_t_u4 _ (by simp only [List.forall_mem_singleton, W, BitVec.toNat_ofNat]; unfold VM_HI at hFlo; omega)]
    exact I.saved p hp
  have hrest : ∀ p ∈ leafSave, u5.getReg p.1 = s.getReg p.1 := by
    intro p hp
    have hs := hsaved4 p hp
    simp only [leafSave, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      simp only [u5, Result.toState_getReg, lfExitSym.res, RegFile.get, E.eval, BinOp.eval, hu4_sp, W, BitVec.add_zero,
        bv_ofNat_add, Nat.add_zero]
      exact hs)
  have hu5_2 : u5.getReg .x2 = s.getReg .x2 := by
    simp only [u5, Result.toState_getReg, lfExitSym.res, RegFile.get, E.eval, BinOp.eval, hu4_sp, W, bv_ofNat_add, hsp]
  have hr_s_u5 : RegsPreserved callerClob s u5 := fun reg hreg => by
    by_cases h2 : reg = .x2
    · subst h2; exact hu5_2
    by_cases hin : reg ∈ leafSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hin
      exact hrest p hp
    · have hr5 : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x27] u4 u5 :=
        SymState.regsPreserved rfl u4 _
      have hnt : reg ∉ leafAll := fun h => by
        have hsub : ∀ r ∈ leafAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ leafSave.map Prod.fst := by decide
        rcases hsub reg h with h1 | h1 | h1
        exacts [hreg h1, h2 h1, hin h1]
      have hnr5 : reg ∉ ([Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x27] : List Reg) := fun h => by
        have hsub : ∀ r ∈ ([Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x27] : List Reg),
            r ∈ callerClob ∨ r = .x2 ∨ r ∈ leafSave.map Prod.fst := by decide
        rcases hsub reg h with h1 | h1 | h1
        exacts [hreg h1, h2 h1, hin h1]
      have hnr2 : reg ∉ ([Reg.x1, .x5, .x6, .x10, .x24] : List Reg) := fun h => by
        have hsub : ∀ r ∈ ([Reg.x1, .x5, .x6, .x10, .x24] : List Reg), r ∈ callerClob ∨ r ∈ leafSave.map Prod.fst := by decide
        rcases hsub reg h with h1 | h1
        exacts [hreg h1, hin h1]
      have hnr4 : reg ∉ (Reg.x24 :: callerClob) := fun h => by
        rcases List.mem_cons.mp h with h1 | h1
        · exact hin (by subst h1; decide)
        · exact hreg h1
      rw [hr5 reg hnr5, r4 reg hnr4, hr_u2_u3 reg (fun h => hreg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)),
        hr_t_u2 reg hnr2, I.keep reg hnt]
  refine ⟨u5, _, by decide, by decide, PSteps.of_eq ((((st1.trans st2).trans st3).trans st4).trans st5) (by decide) rfl, ?_,
    hr_s_u5, fun a ha => ?_, hm_t_u5, ⟨hld, fun j hj => ?_⟩⟩
  · have hpc5 : u5.pc = u4.getMem (W (F + 0)) &&& ~~~1#64 := by
      simp only [u5, Result.toState_pc, lfExitSym.res, E.eval, BinOp.eval, hu4_sp, W, BitVec.add_zero, bv_ofNat_add,
        Nat.add_zero]; rfl
    rw [hpc5, hsaved4 (.x1, 0) (by decide)]
  · have hs := ha (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96) (by simp)
    rw [hm_t_u5 a (by simpa using hs)]
    apply I.mem a
    intro r hr
    exact ha r (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)
  · have e2 := slots j hj
    unfold NodeAt at e2 ⊢
    simp only [hm45]
    exact e2

/-! ### Common Chain Prefix (`+26..39`: `poly_at` + header) & Merge (`+70..79`) -/

private theorem lf_chain_pre {F l tree lf sv c : Nat} {cb : Word} {cs : List Nat} {s : MachineState}
    (hl : l < 4) (hlf : lf < 4096) (hc : c < htL l) (hsv : sv < 2 ^ 64)
    (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (hpc : s.pc = lfP 26) (h : TreeT.LeafRegs s F l tree lf sv cb c) :
    GuestRun s (pure ()) 2680 0 (fun u _ =>
      u.pc = (if sv = 0 then lfP 65 else lfP 40) ∧
      NodeRegs u .x10 .x11 .x12 (startOf cs lf c) ∧
      u.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 ∧
      Fr callerClob [(F - 32, F)] s u) := by
  have hc22 : c < 22 := by have := (TreeT.htL_bd hl).2.1; omega
  have st1 : ColdSteps s 8 14 (lfArgSym.res.toState s) := lfBlock lfArgSym (by decide) s hpc trivial
  let u1 := lfArgSym.res.toState s
  have hu1_pc : u1.pc = SG_PC_poly_at := rfl
  have hu1_ra : u1.getReg .x1 = lfP 34 := rfl
  have hu1_sp : u1.getReg .x2 = W F := h.r2
  have hu1_10 : u1.getReg .x10 = W (L_MAX * (lf % 12) + c + 1) := by
    simp only [u1, Result.toState_getReg, lfArgSym.res, RegFile.get, E.eval, BinOp.eval, h.r18, h.r27, W,
      rv64_remu_ofNat lf 12 (by omega) (by decide) (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, L_MAX]
    omega
  have hu1_11 : u1.getReg .x11 = cb := h.r22
  have hsp_ok : StackOK u1 32 := ⟨by rw [hu1_sp, W, bv_ofNat_toNat_of_lt (by omega)]; exact hF8,
    by rw [hu1_sp, W, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI at hFlo; omega,
    by rw [hu1_sp, W, bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega⟩
  have hpa := hyb_poly_at u1 hu1_pc (L_MAX * (lf % 12) + c + 1) cb cs (by simp [L_MAX]; omega) hcb
    (TreeT.coef_keep (s := s) (t := u1) (rs := []) (fun _ _ => rfl) hcs hcb (by simp))
    hsp_ok (by rw [hu1_sp, W, bv_ofNat_toNat_of_lt (by omega)]; omega) hu1_10 hu1_11
  refine (GuestRun.andThen (c := 6) (GuestRun.steps st1 (by decide) hpa) fun u2 _ ⟨hpc2, hnd2, hret2⟩ => ?_).mono
    (by decide) le_rfl (fun _ _ h => h)
  have hu2_pc : u2.pc = lfP 34 := hpc2.trans (by rw [hu1_ra]; decide)
  have st2 : ColdSteps u2 6 6 (lfHdrSym.res.toState u2) := lfBlock lfHdrSym (by decide) u2 hu2_pc trivial
  let u3 := lfHdrSym.res.toState u2
  have hu2_8 : u2.getReg .x8 = W l := (hret2.2.1 _ (by decide)).trans h.r8
  have hu2_18 : u2.getReg .x18 = W lf := (hret2.2.1 _ (by decide)).trans h.r18
  have hu2_19 : u2.getReg .x19 = W sv := (hret2.2.1 _ (by decide)).trans h.r19
  have hu2_27 : u2.getReg .x27 = W c := (hret2.2.1 _ (by decide)).trans h.r27
  have hu3_pc : u3.pc = if sv = 0 then lfP 65 else lfP 40 := by
    ev [u3, lfHdrSym.res, hu2_19, W]
    by_cases h0 : sv = 0
    · subst h0; decide
    · have hne : (W sv == 0#64) = false := beq_false_of_ne (by
        intro heq; have := congrArg BitVec.toNat heq; rw [W, bv_ofNat_toNat_of_lt hsv] at this; exact h0 (by simpa using this))
      rw [if_neg h0, hne]; decide
  have hu3_13 : u3.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
    simp only [u3, Result.toState_getReg, lfHdrSym.res, RegFile.get, E.eval, BinOp.eval, hu2_8, hu2_18, hu2_27, W]
    exact packHdr0_fHt l lf c (by omega) hlf (by omega)
  have hfr1 : Fr callerClob [(F - 32, F)] s u1 :=
    ⟨(SymState.regsPreserved (clob := [.x1, .x5, .x10, .x11]) rfl s _).mono (by decide), fun _ _ => rfl⟩
  have hfr2 : Fr callerClob [(F - 32, F)] u1 u2 :=
    ⟨hret2.2.1, fun a ha => hret2.2.2 a (by
      simp only [List.forall_mem_singleton, stk, hu1_sp, W, bv_ofNat_toNat_of_lt (by omega : F < 2 ^ 64)]
      exact ha _ List.mem_cons_self)⟩
  have hfr3 : Fr callerClob [(F - 32, F)] u2 u3 :=
    ⟨(SymState.regsPreserved (clob := [.x5, .x13]) rfl u2 _).mono (by decide), fun _ _ => rfl⟩
  have hfr : Fr callerClob [(F - 32, F)] s u3 := hfr1.trans (hfr2.trans hfr3)
  refine ⟨u3, 6, le_rfl, st2, hu3_pc, hnd2, hu3_13, hfr⟩

/-- Common chain-end store & loop back (`+70..79`, 10 cold steps). -/
private theorem lf_store_merge {F l tree lf sv c : Nat} {cb : Word} {x : Node}
    (hl : l < 4) (hc : c < htL l)
    (s : MachineState) (hpc : s.pc = lfP 70)
    (h : TreeT.LeafRegs s F l tree lf sv cb c) (hnd : NodeRegs s .x10 .x11 .x12 x) :
    ∃ t, ColdSteps s 10 10 t ∧
      t.pc = (if c + 1 < htL l then lfP 26 else lfP 80) ∧
      t.getReg .x27 = W (c + 1) ∧
      t.getReg .x24 = s.getReg .x24 ||| (W (nodeHiBit x) <<< c) ∧
      t.getMem (W (0x1610 + 16 * c)) = nodeLo0 x ∧
      t.getMem (W (0x1618 + 16 * c)) = nodeLo1 x ∧
      Fr [.x5, .x6, .x24, .x27] [(0x1610 + 16 * c, 0x1620 + 16 * c)] s t := by
  have hc22 : c < 22 := by have := (TreeT.htL_bd hl).2.1; omega
  have hL22 : htL l ≤ 22 := (TreeT.htL_bd hl).2.1
  have st : ColdSteps s 10 10 (lfStoreSym.res.toState s) :=
    lfBlock lfStoreSym (by decide) s hpc (by
      ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, lfStoreSym.res, h.r27, W, shl_nat, bv_ofNat_add]
      refine ⟨safe8 (by omega) (by omega) (Or.inl (by omega)), safe8 (by omega) (by omega) (Or.inl (by omega))⟩)
  let t := lfStoreSym.res.toState s
  have hult : (W (c + 1)).ult (W (htL l)) = decide (c + 1 < htL l) := by
    rw [bv_ult_eq, W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hpc' : t.pc = if c + 1 < htL l then lfP 26 else lfP 80 := by
    ev [t, lfStoreSym.res, h.r27, h.r20, W, bv_ofNat_add, hult]
    by_cases hlt : c + 1 < htL l <;> simp only [hlt, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> decide
  have h24 : t.getReg .x24 = s.getReg .x24 ||| (W (nodeHiBit x) <<< c) := by
    have hsh : (W c).toNat % 64 = c := by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega
    simp only [t, Result.toState_getReg, lfStoreSym.res, RegFile.get, E.eval, BinOp.eval, h.r27, hnd.2.2, hsh, W]
  have hne : W (0x1610 + 16 * c) ≠ W (0x1618 + 16 * c) := by
    rw [ne_eq, W, W, ofNat_inj (by omega) (by omega)]; omega
  have he0 : c * 16 + 5648 = 0x1610 + 16 * c := by omega
  have he1 : c * 16 + 5656 = 0x1618 + 16 * c := by omega
  have hm0 : t.getMem (W (0x1610 + 16 * c)) = nodeLo0 x := by
    simp only [t, Result.toState_getMem, lfStoreSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      h.r27, show (4#64 : Word).toNat % 64 = 4 from rfl, shl_nat, bv_ofNat_add, Nat.reducePow,
      he0, he1, W, hne, if_false, if_true, hnd.1]
  have hm1 : t.getMem (W (0x1618 + 16 * c)) = nodeLo1 x := by
    simp only [t, Result.toState_getMem, lfStoreSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      h.r27, show (4#64 : Word).toNat % 64 = 4 from rfl, shl_nat, bv_ofNat_add, Nat.reducePow,
      he0, he1, W, if_true, hnd.2.1]
  have hmem : MemEqOutside [(0x1610 + 16 * c, 0x1620 + 16 * c)] s t := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha _ List.mem_cons_self
    simp only [lfStoreSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval, E.eval, BinOp.eval, h.r27, W, show (4#64 : Word).toNat % 64 = 4 from rfl,
        shl_nat, bv_ofNat_add, Nat.reducePow, BitVec.toNat_ofNat,
        show 4 % 18446744073709551616 % 64 = 4 from rfl] at h0 <;> omega
  refine ⟨t, st, hpc', by ev [t, lfStoreSym.res, h.r27, W, bv_ofNat_add], h24, hm0, hm1,
    SymState.regsPreserved rfl s _, hmem⟩

private theorem lf_one_chain_low {F l tree lf sv c : Nat} {cb : Word} {cs ds : List Nat} {es : List Node} {r a b : Nat} {s : MachineState}
    (hl3 : l < 3) (hlf : lf < 4096) (hc : c < htL l) (hR : Rt l c r a b)
    (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x3600)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ds.getD c 0 < htW l) (h0 : sv = 0)
    (hpc : s.pc = lfP 26) (h : TreeT.LeafRegs s F l tree lf sv cb c)
    (hpre : TreeT.FoldPre s l tree c es) :
    GuestRun s (TreeT.oneChainM l tree lf cs ds es c) (3550 + 2 * r + b * (htW l - 1)) (htW l - 1) (fun u y =>
      u.pc = lfP 70 ∧ NodeRegs u .x10 .x11 .x12 y.1 ∧
      Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), slotR sv c, (F - 32, F), (F + 104, F + 128)] s u ∧
      (sv ≠ 0 → NodeAt u (W (sv + 32 * c)) y.2) ∧
      (foldA l ≤ c → PairBlk u l tree es)) := by
  have hl : l < 4 := by omega
  obtain ⟨_, hL2, _, hW2, _⟩ := TreeT.htL_bd hl
  have hc22 : c < 22 := by omega
  have hpreRun := lf_chain_pre hl hlf hc (by omega) hF8 hFlo hFhi hcb hcs hpc h
  -- Single full run via `guest_open_pad_low` + `guestRun_ghost`
  have hfst : Prod.fst <$> TreeT.oneChainM l tree lf cs ds es c = TreeT.runM l tree lf c es 0 (htW l - 1) (startOf cs lf c) :=
    TreeT.oneChainM_fst l tree lf cs ds es c (by omega)
  have hmono : GuestRun s (pure () >>= fun _ => TreeT.oneChainM l tree lf cs ds es c) (2680 + (300 + r + b * (htW l - 1))) (0 + (htW l - 1))
      (fun u y => u.pc = lfP 70 ∧ NodeRegs u .x10 .x11 .x12 y.1 ∧
        Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), slotR sv c, (F - 32, F), (F + 104, F + 128)] s u ∧
        (sv ≠ 0 → NodeAt u (W (sv + 32 * c)) y.2) ∧ (foldA l ≤ c → PairBlk u l tree es)) := by
    refine GuestRun.bind hpreRun fun u1 _ ⟨hpc1, hnd1, h13_1, hfr1⟩ => ?_
    rw [if_pos h0] at hpc1
    have R1 := h.keep hfr1.1
    have stG : ColdSteps u1 5 5 (lfGSym.res.toState u1) := lfBlock lfGSym (by decide) u1 hpc1 trivial
    let u2 := lfGSym.res.toState u1
    have hargs2 : ChainArgs u2 l tree lf c 0 (htW l - 1) (startOf cs lf c) :=
      ⟨hnd1, h13_1, R1.r9, rfl, R1.r21, rfl⟩
    have hpre2 : TreeT.FoldPre u2 l tree c es :=
      hpre.keep hl (by change u1.getReg .x24 = _; exact hfr1.1 .x24 (by decide)) (fun a ha => hfr1.2 a ha) (by simp; unfold VM_HI at hFlo; omega)
    have hop := guest_open_pad_low u2 rfl l tree lf c 0 (htW l - 1) (startOf cs lf c) es hR hl3 hc (by omega) R1.r8 hargs2 hpre2
    have hrun_fst : GuestRun u1 (Prod.fst <$> TreeT.oneChainM l tree lf cs ds es c) (300 + r + b * (htW l - 1)) (htW l - 1)
        (fun u fin => u.pc = lfP 70 ∧ NodeRegs u .x10 .x11 .x12 fin ∧
          Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), slotR sv c, (F - 32, F), (F + 104, F + 128)] s u ∧
          (foldA l ≤ c → PairBlk u l tree es)) := by
      rw [hfst]
      refine (GuestRun.steps stG le_rfl hop).mono (by omega) le_rfl fun u fin ⟨hpc', hnd', hret', hpb'⟩ => ?_
      have hfrG : Fr callerClob [] u1 u2 := ⟨(SymState.regsPreserved (clob := [.x1, .x14, .x15, .x16, .x17]) rfl u1 _).mono (by decide), fun _ _ => rfl⟩
      have hfr_u : Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0)] u2 u := ⟨hret'.2.1, hret'.2.2⟩
      have hfr_all : Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), slotR sv c, (F - 32, F), (F + 104, F + 128)] s u :=
        (hfr1.weaken (fun _ h => h) (by simp [FtsOwn.Sub]; omega)).trans
          ((hfrG.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
            (hfr_u.weaken (fun _ h => h) (by simp [FtsOwn.Sub])))
      exact ⟨hpc'.trans (by change (lfP 70) &&& ~~~1#64 = _; decide), hnd', hfr_all, hpb'⟩
    exact (guestRun_ghost (0 : Node) hrun_fst).mono le_rfl le_rfl fun u y ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, h3, fun hne => absurd h0 hne, h4⟩
  simpa only [pure_bind] using hmono.mono (by omega) (by omega) (fun _ _ h => h)

private theorem lf_step_low {F l tree lf sv : Nat} {cb : Word} (cs ds : List Nat) (s : MachineState)
    (hl3 : l < 3) (hlf : lf < 4096)
    (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x3600)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (h0 : sv = 0)
    (i : Nat) (xs : List (Node × Node)) (t : MachineState) (hi : i < htL l)
    (I : ColdLeafInv F l tree lf sv cb s [] i xs t) (es : List Node)
    (hes : foldA l ≤ i → es = (xs.map Prod.fst).take (foldA l)) {r a b : Nat} (hR : Rt l i r a b) :
    GuestRun t (TreeT.oneChainM l tree lf cs ds es i) (3850 + 2 * r + b * (htW l - 1)) (htW l - 1)
      (fun u y => ColdLeafInv F l tree lf sv cb s [] (i + 1) (xs ++ [y]) u) := by
  have hl : l < 4 := by omega
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := TreeT.htL_bd hl
  have pre : TreeT.FoldPre t l tree i es := fun h => by rw [hes h]; exact I.pre hl h
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have sR : TreeT.saveR sv l = (0, 0) ∧ slotR sv i = (0, 0) := by simp [TreeT.saveR, slotR, h0]
  have hmemI : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), TreeT.saveR sv l, (F - 32, F + 128)] s t := I.mem
  have hcs_t : CoefAt t cb cs := TreeT.coef_keep hmemI hcs hcb (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [sR.1]; unfold VM_HI at hFlo; omega)
  have hrun := lf_one_chain_low hl3 hlf hi hR hF8 hFlo hFhi hsv8 hsv hcb hcs_t (hds i) h0 (by rw [I.pc, if_pos hi]) I.regs pre
  refine (GuestRun.andThen (c := 10) hrun fun u y ⟨p1, n1, hfr1, o1, oP⟩ => ?_).mono (by omega) le_rfl (fun _ _ h => h)
  have R := I.regs.keep hfr1.1
  obtain ⟨v, st, p2, x27, x24, g0, g1, hfr2⟩ := lf_store_merge hl hi u p1 R n1
  have k : ∀ reg, reg ∉ [Reg.x5, .x6, .x24, .x27] → v.getReg reg = u.getReg reg := hfr2.1
  have M : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → (a.toNat < 0x3600 ∨ 0x38d0 ≤ a.toNat) →
      (a.toNat < 0x1610 + 16 * i ∨ 0x1620 + 16 * i ≤ a.toNat) → (a.toNat < F - 32 ∨ F ≤ a.toNat) →
      (a.toNat < F + 104 ∨ F + 128 ≤ a.toNat) → (sv = 0 ∨ a.toNat < sv + 32 * i ∨ sv + 32 * i + 32 ≤ a.toNat) →
      v.getMem a = t.getMem a := by
    intro a h1 h6 h2 h3 h4 h5
    rw [hfr2.2 a (by simp only [List.forall_mem_singleton]; exact h2), hfr1.2 a]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [sR.2]; omega
  have hlen := I.len
  refine ⟨v, 10, le_rfl, st, p2,
    ⟨(k _ (by decide)).trans R.r2, (k _ (by decide)).trans R.r8, (k _ (by decide)).trans R.r9,
     (k _ (by decide)).trans R.r18, (k _ (by decide)).trans R.r19, (k _ (by decide)).trans R.r20,
     (k _ (by decide)).trans R.r21, (k _ (by decide)).trans R.r22, x27⟩,
    by simp [hlen], ?_,
    (I.keep.trans hfr1.1 (fun _ h => h) (by decide)).trans hfr2.1 (fun _ h => h) (by decide),
    fun a ha => ?_, fun p hp => ?_, fun j hj => ?_, fun n h1 h2 h3 => ?_, fun h => ?_⟩
  · rw [x24, hfr1.1 .x24 (by decide), I.hi, List.map_append, List.map_singleton]
    simp only [W]
    rw [← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega), List.length_map, hlen]
  · have ha' := ha
    simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [M a (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [sR.1] at ha'; omega), I.mem a ha]
  · have h104 : p.2 ≤ 96 := by revert p; decide
    rw [M _ (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega)
      (by natw; omega) (by natw; omega) (by natw; unfold VM_HI at hFlo; omega), I.saved p hp]
  · rw [TreeT.getD_snoc _ _ _ _ (by omega), hlen]
    split_ifs with hlt
    · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; omega),
          M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; omega)]
      exact I.ends j hlt
    · obtain rfl : j = i := by omega
      exact ⟨g0, g1⟩
  · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; omega)]
    exact I.zero n (by omega) h2 h3
  · have e : (((xs ++ [y]).map Prod.fst).take (foldA l)) = es := by
      rw [hes (by omega), List.map_append, List.take_append_of_le_length (by rw [List.length_map]; omega)]
    rw [e]
    exact TreeT.pairKeep hl (oP (by omega)) hfr2.2 (by simp only [List.forall_mem_singleton]; omega)

/-! ### The inactive leaf, layers `l < 3` (PR 898 `htLeaf_layout` as cold guest code) -/

private theorem erase_dup {run : Sparse.Run} (hr : Sparse.Chain run) (n : Nat) (x : Node) :
    Sparse.Erases (run 0 n x >>= fun y => pure (y,y)) (fun p => (p.1, ([] : List Node)))
      (traceM run false n 0 x) := by
  intro δ k
  rw [Sparse.trace_false hr]
  simp only [bind_assoc, pure_bind]

private theorem folded_in (l tree lf c : Nat) (es : List Node) (st n : Nat) (x : Node) :
    PathInv InChain (foldChainM l tree lf c es st (n+1) x) := by
  induction n generalizing st x with
  | zero =>
    rw [foldChainM]
    intro a
    change InChain (chainNodeOf a)
    have := (a.extractLsb' 0 121).isLt
    unfold InChain CHAIN_RADIX chainNodeOf HI_A
    rw [BitVec.toNat_ofNat]
    omega
  | succ n ih =>
    rw [foldChainM]
    exact fun a => ih _ _

private theorem seq_in (f : Nat → OracleComp HashSpec (Node × Node))
    (hf : ∀ c, PathInv (fun p => InChain p.1) (f c)) (n i : Nat) :
    PathInv (fun ys => ∀ x ∈ ys.map Prod.fst, InChain x) (seqM f n i) := by
  induction n generalizing i with
  | zero => rw [seqM]; exact fun _ h => nomatch h
  | succ n ih =>
    rw [seqM]
    refine PathInv.bind (hf i) fun x hx => PathInv.bind (ih _) fun xs hxs => ?_
    change ∀ y ∈ (x :: xs).map Prod.fst, InChain y
    rw [List.map_cons, List.forall_mem_cons]
    exact ⟨hx, hxs⟩

/-- Cold guest `CODE_SG_ht_leaf` for layers `l < 3`, inactive leaf (`x13 = 0`, PR 898): the three absorbing ends go
    to `0x70000 + 96 * lf`, no leaf query. `116,200` cycle budget, `htL l * (htW l - 1)` blocks. -/
theorem guest_ht_leaf_low (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf)
    (l tree lf : Nat) (cs : List Nat) (cb : Word) (hl3 : l < 3)
    (hlf : lf < htN l) (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (hsp : StackOK s 160) (hvm_sp : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = W l) (ha1 : s.getReg .x11 = W tree)
    (ha2 : s.getReg .x12 = W lf) (ha3 : s.getReg .x13 = 0#64)
    (ha4 : s.getReg .x14 = W (htL l)) (ha5 : s.getReg .x15 = W (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    GuestRun s (htLeafM l tree lf cs false) 116200 (htL l * (htW l - 1)) (fun u r =>
      Ret s u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0),
        (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), stk s 160] ∧
      TreeT.staged u lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ r.2 = []) := by
  have hl : l < 4 := by omega
  obtain ⟨hL1, hL2, hW1, hW2, hA, -⟩ := TreeT.htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hN := TreeT.htN_bd hl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = W (F + 128) := by rw [← hF, W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hF] at sp8 splo sphi hvm_sp
  have hds : ∀ c, ([] : List Nat).getD c 0 < htW l := fun c => by simp; omega
  obtain ⟨t, stP, p1, R1, x24, r1, m1, S1, z1⟩ :=
    lf_prol (sv := 0) s hpc hx2 (by omega) (by omega) sphi ha0 ha1 ha2 (by rw [ha3]; try rfl) ha4 ha5 ha6
  have I0 : ColdLeafInv F l tree lf 0 cb s [] 0 [] t := by
    refine ⟨by rw [p1, if_pos (by omega)], R1, rfl, x24, r1, m1.mono fun a ha => ?_, S1,
      fun _ h => absurd h (by omega), fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun h => absurd h (by omega)⟩
    simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    omega
  have step := lf_step_low (F := F) (l := l) (tree := tree) (lf := lf) (sv := 0) (cb := cb) cs [] s hl3 (by omega)
    (by omega) (by omega) sphi (by decide) (by decide) hcb hcs hds rfl
  let f1 : Nat → OracleComp HashSpec (Node × Node) := fun c => do
    let y ← htChainM l tree lf c 0 (htW l - 1) (startOf cs lf c)
    pure (y, y)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × Node) := fun es c => do
    let y ← foldChainM l tree lf c es 0 (htW l - 1) (startOf cs lf c)
    pure (y, y)
  have e1 : ∀ c < foldA l, f1 c = TreeT.oneChainM l tree lf cs [] [] c := fun c hc => by
    simp [f1, TreeT.oneChainM, TreeT.runM, hc, htChainM]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = TreeT.oneChainM l tree lf cs [] es c := fun es c hc => by
    simp [f2, TreeT.oneChainM, TreeT.runM, Nat.not_lt.2 hc, foldChainM]
  have loop1 := GuestRun.seq (f := f1) (n := foldA l) (K := 3850 + 2 * 35 + 23 * (htW l - 1)) (B := htW l - 1)
    (ColdLeafInv F l tree lf 0 cb s [])
    (fun i xs u hi _ I => by rw [e1 i hi]; exact step i xs u (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)) I0
  have num : 30 * 167 + foldA l * (3850 + 2 * 35 + 23 * (htW l - 1)) +
        ((3850 + 2 * 222 + 28 * (htW l - 1) + 2 * (3850 + 2 * 47 + 28 * (htW l - 1))) + 1980) ≤ 116200 ∧
      foldA l * (htW l - 1) + (2 + 1) * (htW l - 1) = htL l * (htW l - 1) := by interval_cases l <;> decide
  have e : htLeafM l tree lf cs false = seqM f1 (foldA l) 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 (foldA l) >>= fun ys =>
      pure (ys.map Prod.fst, ([] : Active)) := by
    unfold htLeafM
    rw [Sparse.Erases.seq (fun c => erase_dup (Sparse.lowChain l tree lf c) (htW l - 1) (startOf cs lf c))]
    refine bind_congr fun xs => ?_
    simp only [List.map_map, Function.comp_def]
    rw [Sparse.Erases.seq (fun c => erase_dup (Sparse.highChain l tree lf c (xs.map Prod.fst)) (htW l - 1) (startOf cs lf c))]
    simp only [List.map_map, Function.comp_def, Bool.false_eq_true, if_false]
    rfl
  rw [e]
  refine (GuestRun.steps stP le_rfl (GuestRun.bind loop1
      (K' := (3850 + 2 * 222 + 28 * (htW l - 1) + 2 * (3850 + 2 * 47 + 28 * (htW l - 1))) + 1980)
      (B' := (2 + 1) * (htW l - 1) + 0) fun t1 ws ⟨_, I1⟩ => ?_)).mono (by omega) (by omega) (fun _ _ h => h)
  have hes : (ws.map Prod.fst).take (foldA l) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
  let J := fun i xs u => ColdLeafInv F l tree lf 0 cb s [] i xs u ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst
  have step2 : ∀ {r a b : Nat} i xs u, i < htL l → J i xs u → Rt l i r a b →
      GuestRun u (f2 (ws.map Prod.fst) i) (3850 + 2 * r + b * (htW l - 1)) (htW l - 1) fun v y => J (i + 1) (xs ++ [y]) v :=
    fun i xs u hi ⟨I, h1, h2⟩ hR => by
      rw [e2 _ i h1]
      exact (step i xs u hi I _ (fun _ => h2.symm) hR).mono le_rfl le_rfl fun v y I' =>
        ⟨I', by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩
  have loop2 := guestRun_seq_first (f := f2 (ws.map Prod.fst)) (Inv := J) (htL l) 2 (foldA l) ws t1 (by omega) I1.len
    (step2 (foldA l) ws t1 (by omega) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
    (fun j bs u hgt hj _ Ij => step2 j bs u hj Ij (Or.inr (Or.inr ⟨hgt, rfl, rfl, rfl⟩)))
  have hIn := seq_in (f2 (ws.map Prod.fst)) (fun i => by
    show PathInv _ (foldChainM l tree lf i (ws.map Prod.fst) 0 (htW l - 1) (startOf cs lf i) >>= fun y => pure (y, y))
    rw [show htW l - 1 = htW l - 2 + 1 by omega]
    exact PathInv.bind (folded_in l tree lf i _ 0 (htW l - 2) _) fun y hy => hy) 3 (foldA l)
  refine GuestRun.bind (guestRun_inv loop2 hIn) (K' := 1980) (B' := 0) fun u ys ⟨⟨_, I, _, _⟩, bound⟩ => ?_
  have hys : (ws ++ ys).drop (foldA l) = ys := by rw [← I1.len, List.drop_left]
  obtain ⟨v, cy, cy1, cy2, st, q1, q2, q3, _, q4⟩ := lf_tail s hl hlf (by omega) (by omega) sphi hx2 (ws ++ ys) u I
  rw [hys] at q4
  refine (GuestRun.steps st cy1 (GuestRun.ret (P := fun u r =>
      Ret s u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0),
        (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), stk s 160] ∧
      TreeT.staged u lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ r.2 = []) (a := (ys.map Prod.fst, ([] : Active))) ?_)).mono
    (by omega) le_rfl (fun _ _ h => h)
  refine ⟨⟨q1, q2, q3.mono fun a ha => ?_⟩, q4, bound, rfl⟩
  simp only [stk, hF, TreeT.saveR, if_true, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at ha ⊢
  and_intros <;> omega

/-! ### The active leaf, layers `l < 3` (PR 898 `htLeaf_active` as cold guest code)

`x13 = slotA (1 + htChainOff l)` selects the active path at word 39: every chain runs through `SG_trace`
(`TreeColdTrace.active_chain`), which records all its states in the row `Trace.row l c` of `activeBase l`. -/

abbrev AHist := List (Node × List Node)
def aEnds (xs : AHist) : List (Node × Node) := xs.map fun y => (y.1, y.1)
private theorem aEnds_fst (xs : AHist) : (aEnds xs).map Prod.fst = xs.map Prod.fst := by
  rw [aEnds, List.map_map]; rfl

private structure ColdActInv (F l tree lf : Nat) (cb : Word) (s : MachineState) (i : Nat) (xs : AHist) (t : MachineState) : Prop where
  base : ColdLeafInv F l tree lf (Trace.sv l) cb s [] i (aEnds xs) t
  rows : ∀ j < i, Trace.SavedRow t (Trace.row l j) (htW l - 1) (xs.getD j (0, [])).2
  chains : ∀ y ∈ xs, InChain y.1

private theorem ColdActInv.len {F l tree lf i : Nat} {cb : Word} {s t : MachineState} {xs : AHist}
    (I : ColdActInv F l tree lf cb s i xs t) : xs.length = i := by
  simpa [aEnds] using I.base.len

private theorem savedRow_keep {s t : MachineState} {d n : Nat} {xs : List Node} (h : Trace.SavedRow s d n xs)
    (hi : d + 32 * (n + 1) ≤ 0x640000)
    (m : ∀ a : Word, d ≤ a.toNat → a.toNat < d + 32 * (n + 1) → t.getMem a = s.getMem a) :
    Trace.SavedRow t d n xs := by
  refine ⟨h.len, fun j hj => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h.mem j hj
  refine ⟨(m _ ?_ ?_).trans h0, (m _ ?_ ?_).trans h1, (m _ ?_ ?_).trans h2⟩ <;>
    simp only [W, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega

/-- One chain of the active leaf: `+26..39` (start value), `SG_trace` (all states), `+70..79` (store). -/
private theorem lf_step_active (hD : Trace.TraceD) {F l tree lf : Nat} {cb : Word} (cs : List Nat) (s : MachineState)
    (hl3 : l < 3) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (i : Nat) (xs : AHist) (t : MachineState) (hi : i < htL l)
    (I : ColdActInv F l tree lf cb s i xs t) (es : List Node)
    (hes : foldA l ≤ i → es = (xs.map Prod.fst).take (foldA l)) :
    GuestRun t (Trace.perChain l tree lf cs es i) (2680 + Trace.Kc l i + 300) (htW l - 1)
      (fun u y => ColdActInv F l tree lf cb s (i + 1) (xs ++ [y]) u) := by
  have hl : l < 4 := by omega
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := TreeT.htL_bd hl
  obtain ⟨alo, ahi, rlo, rhi, al, ne, lt⟩ := Trace.bounds hl3 hi
  have E : foldA l ≤ i → es = ((aEnds xs).map Prod.fst).take (foldA l) := by rw [aEnds_fst]; exact hes
  have pre : TreeT.FoldPre t l tree i es := fun h => by rw [E h]; exact I.base.pre hl h
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have sR : TreeT.saveR (Trace.sv l) l = (activeBase l, activeBase (l + 1)) := by simp [TreeT.saveR, ne]
  have hcs_t : CoefAt t cb cs := TreeT.coef_keep I.base.mem hcs hcb (by
    simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [sR]; unfold VM_HI at hFlo; omega)
  have hpreRun := lf_chain_pre hl hlf hi lt hF8 hFlo hFhi hcb hcs_t (by rw [I.base.pc, if_pos hi]) I.base.regs
  have hmono : GuestRun t (pure () >>= fun _ => Trace.perChain l tree lf cs es i) (2680 + (Trace.Kc l i + 300)) (0 + (htW l - 1))
      (fun u y => ColdActInv F l tree lf cb s (i + 1) (xs ++ [y]) u) := by
    refine GuestRun.bind hpreRun fun u1 _ ⟨hpc1, hnd1, h13_1, hfr1⟩ => ?_
    rw [if_neg ne] at hpc1
    have R1 := I.base.regs.keep hfr1.1
    have pre1 : TreeT.FoldPre u1 l tree i es :=
      pre.keep hl (hfr1.1 .x24 (by decide)) (fun a ha => hfr1.2 a ha) (by simp; unfold VM_HI at hFlo; omega)
    have run := Trace.active_chain hD cs es hl3 hi hlf hpc1 R1 hF8 hFlo hFhi hnd1 h13_1 pre1
    refine GuestRun.andThen (c := 10) run fun u y ⟨p1, n1, r1, m1, o1, oP, inc⟩ => ?_
    have R := I.base.regs.keep (hfr1.1.trans r1 (fun _ h => h) (fun _ h => h))
    obtain ⟨v, st, p2, x27, x24, g0, g1, hfr2⟩ := lf_store_merge hl hi u p1 R n1
    have k : ∀ reg, reg ∉ [Reg.x5, .x6, .x24, .x27] → v.getReg reg = u.getReg reg := hfr2.1
    have M : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → (a.toNat < 0x3600 ∨ 0x38d0 ≤ a.toNat) →
        (a.toNat < 0x1610 + 16 * i ∨ 0x1620 + 16 * i ≤ a.toNat) → (a.toNat < F - 32 ∨ F ≤ a.toNat) →
        (a.toNat < F + 104 ∨ F + 128 ≤ a.toNat) → (a.toNat < Trace.row l i ∨ Trace.row l i + 32 * htW l ≤ a.toNat) →
        v.getMem a = t.getMem a := by
      intro a h1 h6 h2 h3 h4 h5
      rw [hfr2.2 a (by simp only [List.forall_mem_singleton]; exact h2), m1 a (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Trace.rowRange]
          exact ⟨h1, h6, h5, h4⟩),
        hfr1.2 a (by simp only [List.forall_mem_singleton]; exact h3)]
    have hlen := I.len
    have hbl := I.base.len
    have ea : aEnds (xs ++ [y]) = aEnds xs ++ [(y.1, y.1)] := by simp [aEnds]
    refine ⟨v, 10, le_rfl, st, ⟨⟨p2,
      ⟨(k _ (by decide)).trans R.r2, (k _ (by decide)).trans R.r8, (k _ (by decide)).trans R.r9,
       (k _ (by decide)).trans R.r18, (k _ (by decide)).trans R.r19, (k _ (by decide)).trans R.r20,
       (k _ (by decide)).trans R.r21, (k _ (by decide)).trans R.r22, x27⟩,
      by simp [aEnds, hlen], ?_,
      (I.base.keep.trans (hfr1.1.trans r1 (fun _ h => h) (fun _ h => h)) (fun _ h => h) (by decide)).trans hfr2.1 (fun _ h => h) (by decide),
      fun a ha => ?_, fun p hp => ?_, fun j hj => ?_, fun n h1 h2 h3 => ?_, fun h => ?_⟩, fun j hj => ?_, fun z hz => ?_⟩⟩
    · rw [ea, x24, (hfr1.1.trans r1 (fun _ h => h) (fun _ h => h)) .x24 (by decide), I.base.hi, List.map_append, List.map_singleton]
      simp only [W]
      rw [← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega), List.length_map, hbl]
    · have ha' := ha
      simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, sR] at ha'
      rw [M a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), I.base.mem a ha]
    · have h104 : p.2 ≤ 96 := by revert p; decide
      rw [M _ (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega)
        (by natw; omega) (by natw; omega) (by natw; unfold VM_HI at hFlo; omega), I.base.saved p hp]
    · rw [ea, TreeT.getD_snoc _ _ _ _ (by omega), hbl]
      split_ifs with hlt
      · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; omega),
            M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; omega)]
        exact I.base.ends j hlt
      · obtain rfl : j = i := by omega
        exact ⟨g0, g1⟩
    · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; omega)]
      exact I.base.zero n (by omega) h2 h3
    · have e : (((aEnds (xs ++ [y])).map Prod.fst).take (foldA l)) = es := by
        rw [aEnds_fst, hes (by omega), List.map_append, List.take_append_of_le_length (by rw [List.length_map]; omega)]
      rw [e]
      exact TreeT.pairKeep hl (oP (by omega)) hfr2.2 (by simp only [List.forall_mem_singleton]; omega)
    · rw [TreeT.getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with hlt
      · obtain ⟨_, _, jlo, jhi, -⟩ := Trace.bounds hl3 (show j < htL l by omega)
        have sep : Trace.row l j + 32 * htW l ≤ Trace.row l i := by
          have := Nat.mul_le_mul_right (htW l) hlt
          rw [Nat.succ_mul] at this
          unfold Trace.row; omega
        refine savedRow_keep (I.rows j hlt) (by omega) fun z h1 h2 => ?_
        rw [M z (by omega) (by omega) (by omega) (by unfold VM_HI at hFlo; omega) (by unfold VM_HI at hFlo; omega) (by omega)]
      · obtain rfl : j = i := by omega
        exact savedRow_keep o1 (by omega) fun z h1 h2 => hfr2.2 z (by simp only [List.forall_mem_singleton]; omega)
    · rcases List.mem_append.mp hz with h | h
      · exact I.chains z h
      · rw [List.mem_singleton.mp h]; exact inc
  simpa only [pure_bind, Nat.zero_add, Nat.add_assoc] using hmono

/-- Budget of the active leaf (cold guest cycles beyond the oracle). -/
def KA (l : Nat) : Nat := 30 * 167 + htL l * (2680 + Trace.Kc l 0 + 300) + 1980

/-- Cold guest `CODE_SG_ht_leaf` for the active leaf of layers `l < 3` (PR 898 `htLeaf_active`): all chain states go
    to the rows at `activeBase l`, the three absorbing ends to `0x70000 + 96 * lf`. -/
theorem guest_ht_leaf_active (hD : Trace.TraceD) (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf)
    (l tree lf : Nat) (cs : List Nat) (cb : Word) (hl3 : l < 3)
    (hlf : lf < htN l) (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (hsp : StackOK s 160) (hvm_sp : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = W l) (ha1 : s.getReg .x11 = W tree)
    (ha2 : s.getReg .x12 = W lf) (ha3 : s.getReg .x13 = W (slotA (1 + htChainOff l)))
    (ha4 : s.getReg .x14 = W (htL l)) (ha5 : s.getReg .x15 = W (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    GuestRun s (htLeafM l tree lf cs true) (KA l) (htL l * (htW l - 1)) (fun u r =>
      Ret s u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0),
        (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), (activeBase l, activeBase (l + 1)), stk s 160] ∧
      TreeT.staged u lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ ActiveAt u l r.2) := by
  have hl : l < 4 := by omega
  obtain ⟨hL1, hL2, hW1, hW2, hA, -⟩ := TreeT.htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hN := TreeT.htN_bd hl
  obtain ⟨alo, ahi, _, _, _, ne, _⟩ := Trace.bounds hl3 (show 0 < htL l by omega)
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = W (F + 128) := by rw [← hF, W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hF] at sp8 splo sphi hvm_sp
  obtain ⟨t, stP, p1, R1, x24, r1, m1, S1, z1⟩ :=
    lf_prol (sv := Trace.sv l) s hpc hx2 (by omega) (by omega) sphi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have sR : TreeT.saveR (Trace.sv l) l = (activeBase l, activeBase (l + 1)) := by simp [TreeT.saveR, ne]
  have I0 : ColdActInv F l tree lf cb s 0 [] t := by
    refine ⟨⟨by rw [p1, if_pos (by omega)], R1, rfl, x24, r1, m1.mono fun a ha => ?_, S1,
      fun _ h => absurd h (by omega), fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun h => absurd h (by omega)⟩, fun _ h => absurd h (by omega), fun _ h => nomatch h⟩
    simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, sR] at ha ⊢
    omega
  have step := lf_step_active hD (F := F) (l := l) (tree := tree) (lf := lf) (cb := cb) cs s hl3 (by omega)
    (by omega) (by omega) sphi hcb hcs
  have eK : ∀ c, Trace.Kc l c = Trace.Kc l 0 := fun _ => rfl
  let f1 : Nat → OracleComp HashSpec (Node × List Node) := fun c => traceM (htChainM l tree lf c) true (htW l - 1) 0 (startOf cs lf c)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × List Node) := fun es c =>
    traceM (foldChainM l tree lf c es) true (htW l - 1) 0 (startOf cs lf c)
  have e1 : ∀ c < foldA l, f1 c = Trace.perChain l tree lf cs [] c := fun c hc => by
    simp only [f1, Trace.perChain]
    congr 1; funext j n x; simp [TreeT.runM, hc]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = Trace.perChain l tree lf cs es c := fun es c hc => by
    simp only [f2, Trace.perChain]
    congr 1; funext j n x; simp [TreeT.runM, Nat.not_lt.2 hc]
  have loop1 := GuestRun.seq (f := f1) (n := foldA l) (K := 2680 + Trace.Kc l 0 + 300) (B := htW l - 1)
    (ColdActInv F l tree lf cb s)
    (fun i xs u hi _ I => by
      rw [e1 i hi, ← eK i]
      exact step i xs u (by omega) I [] (fun h => absurd h (by omega))) I0
  have e : htLeafM l tree lf cs true = seqM f1 (foldA l) 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 (foldA l) >>= fun ys =>
      pure (ys.map Prod.fst, (xs ++ ys).map Prod.snd) := by
    simp only [htLeafM, if_true]; rfl
  have num : 30 * 167 + foldA l * (2680 + Trace.Kc l 0 + 300) + (3 * (2680 + Trace.Kc l 0 + 300) + 1980) = KA l ∧
      foldA l * (htW l - 1) + 3 * (htW l - 1) = htL l * (htW l - 1) := by
    unfold KA; constructor <;> rw [← hA] <;> ring
  rw [e]
  refine (GuestRun.steps stP le_rfl (GuestRun.bind loop1
      (K' := 3 * (2680 + Trace.Kc l 0 + 300) + 1980) (B' := 3 * (htW l - 1) + 0) fun t1 ws ⟨_, I1⟩ => ?_)).mono
    (by omega) (by omega) (fun _ _ h => h)
  have hes : (ws.map Prod.fst).take (foldA l) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
  let J := fun i xs u => ColdActInv F l tree lf cb s i xs u ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst
  have step2 : ∀ i xs u, i < htL l → J i xs u →
      GuestRun u (f2 (ws.map Prod.fst) i) (2680 + Trace.Kc l 0 + 300) (htW l - 1) fun v y => J (i + 1) (xs ++ [y]) v :=
    fun i xs u hi ⟨I, h1, h2⟩ => by
      rw [e2 _ i h1, ← eK i]
      exact (step i xs u hi I _ (fun _ => h2.symm)).mono le_rfl le_rfl fun v y I' =>
        ⟨I', by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩
  have loop2 := guestRun_seq_first (f := f2 (ws.map Prod.fst)) (Inv := J) (htL l) 2 (foldA l) ws t1 (by omega) I1.len
    (step2 (foldA l) ws t1 (by omega) ⟨I1, le_rfl, hes⟩)
    (fun j bs u _ hj _ Ij => step2 j bs u hj Ij)
  refine GuestRun.bind (loop2.mono (K' := 3 * (2680 + Trace.Kc l 0 + 300)) (B' := 3 * (htW l - 1)) (by omega) (by omega)
    (fun _ _ h => h)) (K' := 1980) (B' := 0) fun u ys ⟨_, I, _, _⟩ => ?_
  have hys : (aEnds (ws ++ ys)).drop (foldA l) = aEnds ys := by
    rw [aEnds, List.map_append, ← aEnds, ← aEnds, List.drop_left' (by rw [aEnds, List.length_map, I1.len])]
  obtain ⟨v, cy, cy1, cy2, st, q1, q2, q3, q3t, q4⟩ :=
    lf_tail s hl hlf (by omega) (by omega) sphi hx2 (aEnds (ws ++ ys)) u I.base
  rw [hys, aEnds_fst] at q4
  refine (GuestRun.steps st cy1 (GuestRun.ret (P := fun u r =>
      Ret s u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0),
        (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), (activeBase l, activeBase (l + 1)), stk s 160] ∧
      TreeT.staged u lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ ActiveAt u l r.2)
      (a := (ys.map Prod.fst, (ws ++ ys).map Prod.snd)) ?_)).mono (by omega) le_rfl (fun _ _ h => h)
  have hlen := I.len
  refine ⟨⟨q1, q2, q3.mono fun a ha => ?_⟩, q4, fun x hx => ?_, ?_⟩
  · simp only [stk, hF, sR, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] at ha ⊢
    and_intros <;> omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact I.chains y (List.mem_append_right _ hy)
  · have all : ∀ i < htL l, Trace.SavedRow v (Trace.row l i) (htW l - 1) (((ws ++ ys).map Prod.snd).getD i []) := by
      intro i hi'
      have e' : ((ws ++ ys).map Prod.snd).getD i [] = ((ws ++ ys).getD i (0, [])).2 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (ws ++ ys)[i]? <;> rfl
      rw [e']
      obtain ⟨_, _, rlo, rhi, -⟩ := Trace.bounds hl3 hi'
      exact savedRow_keep (I.rows i hi') (by omega) fun z h1 h2 => q3t z (by simp; omega)
    refine ⟨by rw [List.length_map, hlen], fun i hi' => (all i hi').len.trans (by omega), fun i hi' j hj => ?_⟩
    rw [Nat.mul_add 32, ← Nat.add_assoc]
    exact (all i hi').mem j (by omega)

/-! ### Layer 3 Sparse Leaf (`l = 3`): `guest_ht_leaf_sparse` -/

abbrev SparseHist := List (Node × List Node)
def withoutSlots (xs : SparseHist) : List (Node × Node) := xs.map fun y => (y.1, y.1)
def sparseLeafArea (lf : Nat) : Nat × Nat := (SparseAt.addr lf 0 0, SparseAt.addr (lf + 1) 0 0)
def validHist (x : Node × List Node) : Prop := (∀ n ∈ x.2, InChain n) ∧ InChain x.1
def SparseSlotsAt (t : MachineState) (lf : Nat) (cache : Sparse.Slots) : Prop :=
  ∀ c < htL 3, ∀ k < 7, InChain (Sparse.read cache c k) ∧ Nd t (SparseAt.addr lf c k) (Sparse.read cache c k)

private theorem withoutSlots_fst (xs : SparseHist) : (withoutSlots xs).map Prod.fst = xs.map Prod.fst := by
  rw [withoutSlots, List.map_map]; rfl

private theorem save_in (run : Sparse.Run) (h : ∀ j n x, InChain x → PathInv InChain (run j n x))
    (x : Node) (hx : InChain x) : PathInv validHist (Sparse.saveM run x) := by
  refine lv_bind (h _ _ _ hx) fun a ha => lv_bind (h _ _ _ ha) fun b hb =>
    lv_bind (h _ _ _ hb) fun c hc => lv_bind (h _ _ _ hc) fun d hd =>
    lv_bind (h _ _ _ hd) fun e he => lv_bind (h _ _ _ he) fun y hy => lv_pure ?_
  simp [validHist, hx, ha, hb, hc, hd, he, hy]

private structure ColdSparseInv (F lf : Nat) (cb : Word) (s : MachineState) (i : Nat) (xs : SparseHist) (t : MachineState) : Prop where
  inv : ColdLeafInv F 3 0 lf 0 cb s [sparseLeafArea lf] i (withoutSlots xs) t
  slots : ∀ j < i, ∀ k < 7, Nd t (SparseAt.addr lf j k) (((xs.getD j (0, [])).2).getD k 0)

private theorem ColdSparseInv.len {F lf i : Nat} {cb : Word} {s t : MachineState} {xs : SparseHist}
    (I : ColdSparseInv F lf cb s i xs t) : xs.length = i := by
  simpa [withoutSlots] using I.inv.len

private theorem lf_step_sparse {F lf : Nat} {cb : Word} (cs : List Nat) (s : MachineState)
    (hlf : lf < htN 3) (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (i : Nat) (xs : SparseHist) (t : MachineState) (hi : i < htL 3)
    (J : ColdSparseInv F lf cb s i xs t) (es : List Node)
    (hes : foldA 3 ≤ i → es = (xs.map Prod.fst).take (foldA 3)) {r a b : Nat} (hR : Rt 3 i r a b) :
    GuestRun t (Sparse.saveM (TreeT.runM 3 0 lf i es) (startOf cs lf i)) (7930 + 6 * r + b * 42) 42
      (fun u y => ColdSparseInv F lf cb s (i + 1) (xs ++ [y]) u) := by
  have I := J.inv
  have hlf' : lf < 412 := hlf
  have hi' : i < 22 := hi
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have hcs_t : CoefAt t cb cs := TreeT.coef_keep I.mem hcs hcb (by
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      sparseLeafArea, SparseAt.addr, TreeT.saveR, if_true]
    unfold VM_HI at hFlo; omega)
  have hpreRun := lf_chain_pre (l := 3) (tree := 0) (lf := lf) (sv := 0) (by decide) (by omega) hi (by decide) hF8 hFlo hFhi hcb hcs_t (by rw [I.pc, if_pos hi]) I.regs
  have pre : TreeT.FoldPre t 3 0 i es := fun h => by rw [hes h, ← withoutSlots_fst]; exact I.pre (by decide) h
  have hchain : GuestRun t (pure () >>= fun _ => Sparse.saveM (TreeT.runM 3 0 lf i es) (startOf cs lf i))
      (2680 + (150 + (4800 + 6 * r + b * 42))) (0 + 42)
      (fun u y => u.pc = lfP 70 ∧ NodeRegs u .x10 .x11 .x12 y.1 ∧
        Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), (SparseAt.addr lf i 0, SparseAt.addr lf i 0 + 224), (F - 32, F), (F + 104, F + 128)] t u ∧
        (∀ k < 7, Nd u (SparseAt.addr lf i k) (y.2.getD k 0)) ∧
        (foldA 3 ≤ i → PairBlk u 3 0 es)) := by
    refine GuestRun.bind hpreRun fun u1 _ ⟨hpc1, hnd1, h13_1, hfr1⟩ => ?_
    rw [if_pos rfl] at hpc1
    have R1 := I.regs.keep hfr1.1
    have stG : ColdSteps u1 5 5 (lfGSym.res.toState u1) := lfBlock lfGSym (by decide) u1 hpc1 trivial
    let u2 := lfGSym.res.toState u1
    have hpre2 : TreeT.FoldPre u2 3 0 i es :=
      pre.keep (by decide) (by change u1.getReg .x24 = _; exact hfr1.1 .x24 (by decide)) (fun a ha => hfr1.2 a ha) (by simp; unfold VM_HI at hFlo; omega)
    have hsp2 : u2.getReg .x2 = W F := R1.r2
    have hop := guest_open_pad_sparse hF8 (by omega) hFhi hlf hi hR u2 rfl hsp2 R1.r8 R1.r18 R1.r27 h13_1 hnd1 hpre2
    refine (GuestRun.steps stG le_rfl hop).mono le_rfl le_rfl fun u y ⟨hpc', hnd', hx19', hslots', hpb', hfr'⟩ => ?_
    have hfrG : Fr callerClob [] u1 u2 := ⟨(SymState.regsPreserved (clob := [.x1, .x14, .x15, .x16, .x17]) rfl u1 _).mono (by decide), fun _ _ => rfl⟩
    have hfr'_cal : Fr callerClob [(SparseAt.addr lf i 0, SparseAt.addr lf i 0 + 224), (F + 104, F + 128), (0x1000, 0x1060), (0x3600, 0x38d0)] u2 u :=
      ⟨fun reg hreg => by
        by_cases h19 : reg = .x19
        · subst h19; exact hx19'.trans R1.r19.symm
        · exact hfr'.1 reg (by simp [h19, hreg]), hfr'.2⟩
    have hfr_all : Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), (SparseAt.addr lf i 0, SparseAt.addr lf i 0 + 224), (F - 32, F), (F + 104, F + 128)] t u :=
      (hfr1.weaken (fun _ h => h) (by simp [FtsOwn.Sub]; omega)).trans
        ((hfrG.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
          (hfr'_cal.weaken (fun _ h => h) (by simp [FtsOwn.Sub])))
    exact ⟨hpc'.trans (by change (lfP 70) &&& ~~~1#64 = _; decide), hnd', hfr_all, hslots', hpb'⟩
  rw [pure_bind] at hchain
  refine (GuestRun.andThen (c := 10) hchain fun u y ⟨p1, n1, hfr1, o1, oP⟩ => ?_).mono (by omega) (by omega) (fun _ _ h => h)
  have R := I.regs.keep hfr1.1
  obtain ⟨v, st, p2, x27, x24, g0, g1, hfr2⟩ := lf_store_merge (by decide) hi u p1 R n1
  have k : ∀ reg, reg ∉ [Reg.x5, .x6, .x24, .x27] → v.getReg reg = u.getReg reg := hfr2.1
  have M : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → (a.toNat < 0x3600 ∨ 0x38d0 ≤ a.toNat) →
      (a.toNat < 0x1610 + 16 * i ∨ 0x1620 + 16 * i ≤ a.toNat) → (a.toNat < F - 32 ∨ F ≤ a.toNat) →
      (a.toNat < F + 104 ∨ F + 128 ≤ a.toNat) → (a.toNat < SparseAt.addr lf i 0 ∨ SparseAt.addr lf i 0 + 224 ≤ a.toNat) →
      v.getMem a = t.getMem a := by
    intro a h1 h6 h2 h3 h4 h5
    rw [hfr2.2 a (by simp only [List.forall_mem_singleton]; exact h2), hfr1.2 a]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨h1, h6, h5, h3, h4⟩
  have hlen := I.len
  have len := J.len
  refine ⟨v, 10, le_rfl, st, ?_, ?_⟩
  · rw [show withoutSlots (xs ++ [y]) = withoutSlots xs ++ [(y.1, y.1)] by simp [withoutSlots]]
    refine ⟨p2,
      ⟨(k _ (by decide)).trans R.r2, (k _ (by decide)).trans R.r8, (k _ (by decide)).trans R.r9,
       (k _ (by decide)).trans R.r18, (k _ (by decide)).trans R.r19, (k _ (by decide)).trans R.r20,
       (k _ (by decide)).trans R.r21, (k _ (by decide)).trans R.r22, x27⟩,
      by simp [hlen], ?_,
      (I.keep.trans hfr1.1 (fun _ h => h) (by decide)).trans hfr2.1 (fun _ h => h) (by decide),
      fun a ha => ?_, fun p hp => ?_, fun j hj => ?_, fun n h1 h2 h3 => ?_, fun h => ?_⟩
    · rw [x24, hfr1.1 .x24 (by decide), I.hi, List.map_append, List.map_singleton]
      simp only [W]
      rw [← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega), List.length_map, hlen]
    · have ha' := ha
      simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        sparseLeafArea, SparseAt.addr] at ha'
      rw [M a (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold SparseAt.addr; omega), I.mem a ha]
    · have h104 : p.2 ≤ 96 := by revert p; decide
      rw [M _ (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega)
        (by natw; omega) (by natw; omega) (by natw; unfold SparseAt.addr; unfold VM_HI at hFlo; omega), I.saved p hp]
    · rw [TreeT.getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with hlt
      · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold SparseAt.addr; omega),
            M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold SparseAt.addr; omega)]
        exact I.ends j hlt
      · obtain rfl : j = i := by omega
        exact ⟨g0, g1⟩
    · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold SparseAt.addr; omega)]
      exact I.zero n (by omega) h2 h3
    · rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map]; omega), withoutSlots_fst, ← hes (by omega)]
      exact TreeT.pairKeep (by decide) (oP (by omega)) hfr2.2 (by simp only [List.forall_mem_singleton]; omega)
  · intro j hj k' hk
    rw [TreeT.getD_snoc _ _ _ _ (by omega), len]
    split_ifs with hlt
    · have mv : MemEqOutside [(0x1000, 0x38d0), (SparseAt.addr lf i 0, SparseAt.addr lf i 0 + 224), (F - 32, F + 128)] t v := fun z hz => by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz
        exact M z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact (J.slots j hlt k' hk).frame mv (by unfold SparseAt.addr; omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, SparseAt.addr]; unfold VM_HI at hFlo; omega)
    · obtain rfl : j = i := by omega
      exact (o1 k' hk).frame hfr2.2 (by unfold SparseAt.addr; omega) (by simp only [List.forall_mem_singleton, SparseAt.addr]; omega)

private theorem validLoop {f : Nat → OracleComp HashSpec (Node × List Node)} {n i K B : Nat}
    {P : MachineState → SparseHist → Prop} {t : MachineState}
    (h : GuestRun t (seqM f n i) K B P) (r : ∀ j, PathInv validHist (f j)) :
    GuestRun t (seqM f n i) K B (fun u xs => P u xs ∧ ∀ x ∈ xs, validHist x) :=
  (guestRun_inv h (lv_seq' (f := f) (P := validHist) (0, []) n i r)).mono le_rfl le_rfl fun _ _ a => ⟨a.1, a.2.2⟩

private abbrev spLowSave (lf : Nat) (cs : List Nat) (c : Nat) :=
  Sparse.saveM (htChainM 3 0 lf c) (startOf cs lf c)
private abbrev spHighSave (lf : Nat) (cs : List Nat) (es : List Node) (c : Nat) :=
  Sparse.saveM (foldChainM 3 0 lf c es) (startOf cs lf c)

private theorem cold_low_loop {F lf : Nat} {cb : Word} (cs : List Nat) (s : MachineState)
    (hlf : lf < htN 3) (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (t : MachineState) (I0 : ColdSparseInv F lf cb s 0 [] t) :
    GuestRun t (seqM (spLowSave lf cs) (foldA 3) 0) (foldA 3 * (7930 + 6 * 35 + 23 * 42)) (foldA 3 * 42)
      (fun u ws => ColdSparseInv F lf cb s (foldA 3) ws u ∧ ∀ x ∈ ws, validHist x) := by
  have step := lf_step_sparse (F := F) (lf := lf) (cb := cb) cs s hlf hF8 hFlo hFhi hcb hcs
  have loop1_raw := GuestRun.seq (f := spLowSave lf cs) (n := foldA 3) (K := 7930 + 6 * 35 + 23 * 42) (B := 42)
    (ColdSparseInv F lf cb s)
    (fun i xs u hi _ I => by
      have r' := step i xs u (lt_trans hi (by decide)) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)
      have e : TreeT.runM 3 0 lf i [] = htChainM 3 0 lf i := by funext j n x; simp [TreeT.runM, hi]
      rw [e] at r'; exact r') I0
  have check1 : ∀ i, PathInv validHist (spLowSave lf cs i) := fun i =>
    save_in (htChainM 3 0 lf i) (fun j n => htChain_in 3 0 lf i n j) (startOf cs lf i) (start_in cs lf i)
  exact (validLoop loop1_raw check1).mono le_rfl le_rfl fun _ _ ⟨⟨_, I⟩, h⟩ => ⟨I, h⟩

private theorem cold_high_loop {F lf : Nat} {cb : Word} (cs : List Nat) (s : MachineState)
    (hlf : lf < htN 3) (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (t1 : MachineState) (ws : SparseHist) (I1 : ColdSparseInv F lf cb s (foldA 3) ws t1) :
    GuestRun t1 (seqM (spHighSave lf cs (ws.map Prod.fst)) 3 (foldA 3))
      ((7930 + 6 * 222 + 28 * 42) + 2 * (7930 + 6 * 47 + 28 * 42)) (3 * 42)
      (fun u ys => ColdSparseInv F lf cb s (htL 3) (ws ++ ys) u ∧ ∀ x ∈ ys, validHist x) := by
  have step := lf_step_sparse (F := F) (lf := lf) (cb := cb) cs s hlf hF8 hFlo hFhi hcb hcs
  have hes : (ws.map Prod.fst).take (foldA 3) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
  let J := fun i xs u => ColdSparseInv F lf cb s i xs u ∧ foldA 3 ≤ i ∧ (xs.map Prod.fst).take (foldA 3) = ws.map Prod.fst
  have step2 : ∀ {r a b : Nat} i xs u, i < htL 3 → J i xs u → Rt 3 i r a b →
      GuestRun u (spHighSave lf cs (ws.map Prod.fst) i) (7930 + 6 * r + b * 42) 42 fun v y => J (i + 1) (xs ++ [y]) v := fun i xs u hi ⟨I, h1, h2⟩ hR => by
    have r' := step i xs u hi I (ws.map Prod.fst) (fun _ => h2.symm) hR
    have e : TreeT.runM 3 0 lf i (ws.map Prod.fst) = foldChainM 3 0 lf i (ws.map Prod.fst) := by
      funext j n x; simp [TreeT.runM, Nat.not_lt.mpr h1]
    rw [e] at r'
    exact r'.mono le_rfl le_rfl fun v y L =>
      ⟨L, by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩
  have loop2_raw := guestRun_seq_first (f := spHighSave lf cs (ws.map Prod.fst)) (Inv := J) (htL 3) 2 (foldA 3) ws t1 (by decide) I1.len
    (step2 (foldA 3) ws t1 (by decide) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
    (fun j bs u hgt hj _ Ij => step2 j bs u hj Ij (Or.inr (Or.inr ⟨hgt, rfl, rfl, rfl⟩)))
  have check2 : ∀ i, PathInv validHist (spHighSave lf cs (ws.map Prod.fst) i) := fun i =>
    save_in (foldChainM 3 0 lf i (ws.map Prod.fst)) (fun j n => foldChain_in 3 0 lf i (ws.map Prod.fst) n j) (startOf cs lf i) (start_in cs lf i)
  exact (validLoop loop2_raw check2).mono le_rfl le_rfl fun _ _ ⟨⟨_, I, _, _⟩, h⟩ => ⟨I, h⟩

/-- Cold guest `CODE_SG_ht_leaf` for layer 3 (`Sparse.leafM lf cs`, PR 898: stages the three ends, no leaf query):
    `210,000` cycle budget, `924` blocks. -/
theorem guest_ht_leaf_sparse (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf)
    (lf : Nat) (cs : List Nat) (cb : Word) (hlf : lf < htN 3) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hsp : StackOK s 160) (hvm_sp : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = 3#64) (ha1 : s.getReg .x11 = 0#64)
    (ha2 : s.getReg .x12 = W lf) (ha3 : s.getReg .x13 = 0#64) (ha4 : s.getReg .x14 = W (htL 3))
    (ha5 : s.getReg .x15 = W (htW 3 - 1)) (ha6 : s.getReg .x16 = cb) :
    GuestRun s (Sparse.leafM lf cs) 210000 924 (fun u r =>
      Ret s u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), sparseLeafArea lf,
        (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), stk s 160] ∧
      TreeT.staged u lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ SparseSlotsAt u lf r.2) := by
  obtain ⟨sp8, _, sphi⟩ := hsp
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = W (F + 128) := by rw [← hF, W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hF] at sp8 sphi hvm_sp
  have hlf' : lf < 412 := hlf
  obtain ⟨t, stP, p1, R1, x24, r1, m1, S1, z1⟩ := lf_prol (l := 3) (tree := 0) (sv := 0) s hpc hx2 (by omega) (by omega) sphi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : ColdSparseInv F lf cb s 0 [] t := by
    refine ⟨⟨by rw [p1, if_pos (by decide)], R1, rfl, x24, r1, m1.mono fun a ha => ?_, S1,
      fun _ h => absurd h (by omega), fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun h => absurd h (by decide)⟩, fun _ h => absurd h (by omega)⟩
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    omega
  have loop1 := cold_low_loop cs s hlf (by omega) (by omega) sphi hcb hcs t I0
  have eq : Sparse.leafM lf cs = (seqM (spLowSave lf cs) (foldA 3) 0 >>= fun ws =>
      seqM (spHighSave lf cs (ws.map Prod.fst)) 3 (foldA 3) >>= fun ys =>
      pure (ys.map Prod.fst, (ws ++ ys).map Prod.snd)) := rfl
  rw [eq]
  refine (GuestRun.steps stP le_rfl (GuestRun.bind loop1
      (K' := ((7930 + 6 * 222 + 28 * 42) + 2 * (7930 + 6 * 47 + 28 * 42)) + 1980)
      (B' := 3 * 42 + 0) fun t1 ws ⟨I1, rw1⟩ => ?_)).mono (by decide) (by decide) (fun _ _ h => h)
  have loop2 := cold_high_loop cs s hlf (by omega) (by omega) sphi hcb hcs t1 ws I1
  refine GuestRun.bind loop2 (K' := 1980) (B' := 0) fun u ys ⟨I, rw2⟩ => ?_
  have hys : ((withoutSlots (ws ++ ys)).drop (foldA 3)).map Prod.fst = ys.map Prod.fst := by
    rw [List.map_drop, withoutSlots_fst, ← List.map_drop, ← I1.len, List.drop_left]
  obtain ⟨v, cy, cy1, cy2, st, q1, q2, q3, q3t, q4⟩ := lf_tail s (by decide) hlf (by omega) (by omega) sphi hx2 (withoutSlots (ws ++ ys)) u I.inv
  rw [hys] at q4
  refine (GuestRun.steps st cy1 (GuestRun.ret (P := fun u r =>
      Ret s u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), sparseLeafArea lf,
        (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), stk s 160] ∧
      TreeT.staged u lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ SparseSlotsAt u lf r.2) (a := (ys.map Prod.fst, (ws ++ ys).map Prod.snd)) ?_)).mono
    (by omega) le_rfl (fun _ _ h => h)
  refine ⟨⟨q1, q2, q3.mono fun a ha => ?_⟩, q4, fun x hx => ?_, fun j hj k hk => ?_⟩
  · simp only [stk, hF, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, TreeT.saveR, if_true] at ha ⊢
    and_intros <;> omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (rw2 y hy).2
  · have e : ((ws ++ ys).map Prod.snd).getD j [] = ((ws ++ ys).getD j (0, [])).2 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases (ws ++ ys)[j]? <;> rfl
    change InChain (Sparse.read ((ws ++ ys).map Prod.snd) j k) ∧ Nd v _ (Sparse.read ((ws ++ ys).map Prod.snd) j k)
    unfold Sparse.read; rw [e]
    have hmem : (ws ++ ys).getD j (0, []) ∈ ws ++ ys := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [I.len]; exact hj)]
      exact List.getElem_mem ..
    have valid : validHist ((ws ++ ys).getD j (0, [])) := (List.mem_append.mp hmem).elim (rw1 _) (rw2 _)
    change j < 22 at hj
    exact ⟨getD_in zero_chain valid.1 k, (I.slots j hj k hk).frame q3t (by unfold SparseAt.addr; omega)
      (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, SparseAt.addr]; omega)⟩

end ShrincsGolfCandidate.S2769.Machine.TreeCold
