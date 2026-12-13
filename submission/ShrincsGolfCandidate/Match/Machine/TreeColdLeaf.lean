import ShrincsGolfCandidate.Match.Machine.TreeCold1

set_option Elab.async false

/-!
# Guest-VM `ht_leaf` Proofs (`TreeColdLeaf.lean`)

Provides `GuestRun` specifications for cold guest `CODE_SG_ht_leaf` (`SG_PC_ht_leaf = 0x2188`):
- `guest_ht_leaf_low`: layers `l < 3` (`htLeafM l tree lf cs ds`, with optional `sv` mid-node save)
- `guest_ht_leaf_sparse`: layer `3` (`Sparse.leafM lf cs`, populating sparse checkpoints `SparseAt.addr lf c 0..6`)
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
open ShrincsGolfCandidate.S2795.Machine.TreeT (Saved leafSave leafAll leafFrame below_sp)
open ShrincsGolfCandidate.S2769.Machine.SgTop ShrincsGolfCandidate.S2769.Corr
open FtsOwn

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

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
shrincs_block lfC1Sym    := symRun { noAlias := true } (lfC 40 13) (lfP 40) 60
shrincs_block lfC2Sym    := symRun { noAlias := true } (lfC 53 11) (lfP 53) 60
shrincs_block lfC3Sym    := symRun {} (lfC 64 1) (lfP 64) 60
shrincs_block lfGSym     := symRun {} (lfC 65 5) (lfP 65) 60
shrincs_block lfStoreSym := symRun {} (lfC 70 10) (lfP 70) 60
shrincs_block lfFoldSym  := symRun {} (lfC 80 2) (lfP 80) 60
shrincs_block lfHashSym  := symRun { noAlias := true } (lfC 82 13) (lfP 82) 60
shrincs_block lfDblSym   := symRun {} (lfC 96 1) (lfP 96) 60
shrincs_block lfExitSym  := symRun {} (lfC 97 12) (lfP 97) 60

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
    (h : GuestRun s p K B P) (hq : Leaves Q p) :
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
  mem : MemEqOutside (extraR ++ [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), TreeT.saveR sv (htL l), (F - 32, F + 128)]) s t
  saved : Saved leafSave F s t
  ends : ∀ j < i, t.getMem (W (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0).1 ∧ t.getMem (W (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0).1
  zero : ∀ n, 0x1610 + 16 * i ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (W n) = 0#64
  opened : sv ≠ 0 → ∀ j < i, NodeAt t (W (sv + 32 * j)) (xs.getD j 0).2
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

/-- Shared tail (`+80..108`): `fold_buf`, leaf hash `ECALL`, `guest_dbl`, restore 10 regs & return. -/
private theorem lf_tail {F l tree lf sv : Nat} {cb : Word} {extraR : List (Nat × Nat)}
    (s : MachineState) (hl : l < 4) (hlf : lf < 4096)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hsv : sv + 704 ≤ 0x3600) (hw : sv ≠ 0 → 0x2000 ≤ sv)
    (hsp : s.getReg .x2 = W (F + 128))
    (xs : List (Node × Node)) (t : MachineState)
    (I : ColdLeafInv F l tree lf sv cb s extraR (htL l) xs t) :
    GuestRun t (hQuery (wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst)) >>= Scheme.Fold.leafFinM l tree lf) 1800 (1 + dblN l) (fun u nd =>
      u.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s u ∧
      MemEqOutside (extraR ++ [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), TreeT.saveR sv (htL l), (F - 32, F + 128)]) s u ∧
      MemEqOutside [(0x1040, 0x1060), (0x1600, 0x1780)] t u ∧
      NodeRegs u .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
      (sv ≠ 0 → ∀ j < htL l, NodeAt u (W (sv + 32 * j)) (xs.getD j 0).2)) := by
  obtain ⟨hL1, hL2, _, _, hA, _⟩ := TreeT.htL_bd hl
  have hlen := I.len
  have hpc0 : t.pc = lfP 80 := by rw [I.pc, if_neg (by omega)]
  have st1 : ColdSteps t 2 2 (lfFoldSym.res.toState t) := lfBlock lfFoldSym (by decide) t hpc0 trivial
  let u1 := lfFoldSym.res.toState t
  have hu1_10 : u1.getReg .x10 = W (htL l) := I.regs.r20
  obtain ⟨u2, st2, hpc2, hu2_10, hu2_24, hr2, hm2⟩ := cold_fold_buf u1 (htL l) rfl (by omega) hL2 hu1_10
  have hu2_pc : u2.pc = lfP 82 := hpc2.trans (by change (lfP 82) &&& ~~~1#64 = _; decide)
  have hu2_8 : u2.getReg .x8 = W l := (hr2 _ (by decide)).trans I.regs.r8
  have hu2_9 : u2.getReg .x9 = W tree := (hr2 _ (by decide)).trans I.regs.r9
  have hu2_18 : u2.getReg .x18 = W lf := (hr2 _ (by decide)).trans I.regs.r18
  have hbufl : 0x15d0 + 16 * htL l = 0x1720 ∨ 0x15d0 + 16 * htL l = 0x1730 := by interval_cases l <;> decide
  have st3 : ColdSteps u2 13 13 (lfHashSym.res.toState u2) :=
    lfBlockNA lfHashSym (by decide) u2 hu2_pc (by
      ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, lfHashSym.res, hu2_10, W]
      rcases hbufl with hB | hB <;> rw [hB] <;> decide)
  let u3 := lfHashSym.res.toState u2
  have hst_pre : ColdSteps t 22 22 u3 := PSteps.of_eq ((st1.trans st2).trans st3) (by decide) (by decide)
  have hu3_pc : u3.pc = lfP 95 := rfl
  have hf_ec : fetch signImage u3 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_SG_ht_leaf 95 0x00000073#32 rfl u3 hu3_pc]; rfl
  have hu3_5 : u3.getReg .x5 = 0#64 := rfl
  have hu3_10 : u3.getReg .x10 = W (0x15d0 + 16 * htL l) := hu2_10
  have hu3_11 : u3.getReg .x11 = 64#64 := rfl
  have hu3_12 : u3.getReg .x12 = ADDR_HOUT := rfl
  have hv_ec : hashArgumentsValid u3 = true := by
    unfold hashArgumentsValid; rw [hu3_10, hu3_11, hu3_12]; rcases hbufl with hB | hB <;> rw [hB] <;> decide
  have hsafe_ec : SafeHash u3 := by
    unfold SafeHash; rw [hu3_10, hu3_11, hu3_12]; rcases hbufl with hB | hB <;> rw [hB] <;> decide
  have hcold_ec : ColdPC u3.pc := by unfold ColdPC; rw [hu3_pc]; decide
  have hld : ((xs.drop (foldA l)).map Prod.fst).length = 3 := by rw [List.length_map, List.length_drop]; omega
  have hhm : hiMaskOf ((xs.drop (foldA l)).map Prod.fst) < 2 ^ 24 :=
    lt_of_lt_of_le (hiMaskOf_lt_pow _) (Nat.pow_le_pow_right (by decide) (by omega))
  have h24 : u2.getReg .x24 = W (hiMaskOf ((xs.drop (foldA l)).map Prod.fst)) := by
    rw [hu2_24]
    have e := TreeT.hiMaskOf_append ((xs.take (foldA l)).map Prod.fst) ((xs.drop (foldA l)).map Prod.fst)
    have hlt := hiMaskOf_lt_pow ((xs.take (foldA l)).map Prod.fst)
    have hall := hiMaskOf_lt_pow (xs.map Prod.fst)
    rw [← List.map_append, List.take_append_drop] at e
    rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)] at e hlt
    rw [List.length_map] at hall
    have h64 : hiMaskOf (xs.map Prod.fst) < 2 ^ 64 := hall.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    change t.getReg .x24 >>> (htL l - 3) = _
    rw [I.hi, show htL l - 3 = foldA l by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64,
      Nat.mod_eq_of_lt (hhm.trans (by decide)), Nat.shiftRight_eq_div_pow, e,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hm3_out : MemEqOutside [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)] t u3 := by
    have hm3' : MemEqOutside [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)] u2 u3 := by
      apply SymState.memEqOutside u2 _
      intro kv hkv a ha
      have h0 := ha _ List.mem_cons_self
      simp only [lfHashSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> rintro rfl <;>
        simp only [Addr.eval, E.eval, hu2_10, W, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 <;>
        (rcases hbufl with hB | hB <;> rw [hB] at h0 <;> omega)
    exact fun a ha => (hm3' a ha).trans (hm2 a)
  have hq_ec : hashInput u3 = wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst) := by
    unfold wireFoldLeaf wireCircuit
    apply hashInput_eq_mkQuery u3 (W (0x15d0 + 16 * htL l)) 1 (by decide) _ hu3_10 hu3_11
      (by rcases hbufl with hB | hB <;> rw [hB] <;> decide)
      (by rcases hbufl with hB | hB <;> rw [hB] <;> decide)
    intro j hj
    rw [W, ← BitVec.ofNat_add]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.mul_zero, Nat.add_zero, ↓reduceIte]
      have hne : W (0x15d0 + 16 * htL l) ≠ W (0x15d0 + 16 * htL l) + 8#64 := by
        rcases hbufl with hB | hB <;> rw [hB] <;> decide
      simp only [u3, Result.toState_getMem, lfHashSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu2_8, hu2_9, hu2_10, hu2_18, h24, W, BitVec.add_zero, if_neg hne, if_true,
        show (12#64 : Word).toNat % 64 = 12 from rfl,
        show (16#64 : Word).toNat % 64 = 16 from rfl,
        show (40#64 : Word).toNat % 64 = 40 from rfl]
      apply BitVec.eq_of_toNat_eq
      unfold packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF
      have h1 : (256#64 ||| W l <<< 12 ||| W lf <<< 16 ||| W (hiMaskOf ((xs.drop (foldA l)).map Prod.fst)) <<< 40 : Word).toNat =
          256 + l * 2 ^ 12 + lf * 2 ^ 16 + hiMaskOf ((xs.drop (foldA l)).map Prod.fst) * 2 ^ 40 := by
        have e1 : (256#64 ||| W l <<< 12 : Word) = W (256 + l * 2 ^ 12) := by interval_cases l <;> decide
        have e2 : (W (256 + l * 2 ^ 12) ||| W lf <<< 16 : Word) = W (256 + l * 2 ^ 12 + lf * 2 ^ 16) :=
          bv_or_shift_eq_add (by omega) (by decide) (by omega)
        have e3 : (W (256 + l * 2 ^ 12 + lf * 2 ^ 16) ||| W (hiMaskOf ((xs.drop (foldA l)).map Prod.fst)) <<< 40 : Word) =
            W (256 + l * 2 ^ 12 + lf * 2 ^ 16 + hiMaskOf ((xs.drop (foldA l)).map Prod.fst) * 2 ^ 40) :=
          bv_or_shift_eq_add (by omega) (by decide) (by omega)
        rw [e1, e2, e3, W, bv_ofNat_toNat_of_lt (by omega)]
      rw [h1, bv_ofNat_toNat_of_lt (by omega)]; omega
    by_cases hj1 : j = 1
    · subst hj1
      simp only [if_neg (by decide : (1 : Nat) ≠ 0), if_true]
      have heq8 : BitVec.ofNat 64 (0x15d0 + 16 * htL l + 8 * 1) = W (0x15d0 + 16 * htL l) + 8#64 := by
        rcases hbufl with hB | hB <;> rw [hB] <;> decide
      rw [heq8]
      simp only [u3, Result.toState_getMem, lfHashSym.res, memEval, Addr.eval, E.eval, hu2_9, hu2_10, if_true]
    simp only [hj0, hj1, if_false]
    rw [hm3_out _ (by simp only [List.forall_mem_singleton, BitVec.toNat_ofNat]; rcases hbufl with hB | hB <;> rw [hB] <;> omega)]
    unfold nodesPayloadWord
    have hge : ((xs.drop (foldA l)).map Prod.fst)[(j - 2) / 2]? = some (xs.getD (foldA l + (j - 2) / 2) 0).1 := by
      rw [List.getElem?_map, List.getElem?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hge]; dsimp only
    have e := I.ends (foldA l + (j - 2) / 2) (by omega)
    split_ifs with hmod
    · rw [show 0x15d0 + 16 * htL l + 8 * j = 0x1610 + 16 * (foldA l + (j - 2) / 2) by omega]; exact e.1
    · rw [show 0x15d0 + 16 * htL l + 8 * j = 0x1618 + 16 * (foldA l + (j - 2) / 2) by omega]; exact e.2
  have hr_ec : GuestRun u3 (hQuery (wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst))) 26 1 (fun u4 ans => u4 = writeHash u3 ans) :=
    (HybRun.of_hash hf_ec hu3_5 hv_ec hsafe_ec hcold_ec hq_ec).conseq le_rfl fun u4 ans c ⟨h1, _, h3, h4, _⟩ _ =>
      ⟨h1, by rw [h4]; omega, by rw [h4]; exact le_rfl⟩
  have hr_t_u3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x24] t u3 :=
    ((SymState.regsPreserved (clob := [.x1, .x10]) rfl t _).trans hr2 (c := [.x1, .x5, .x6, .x10, .x24]) (by decide) (by decide)).trans
      (SymState.regsPreserved (clob := [.x5, .x6, .x7, .x11, .x12]) rfl u2 _) (by decide) (by decide)
  have hdblN : 1 ≤ dblN l := by interval_cases l <;> decide
  refine (GuestRun.steps hst_pre le_rfl (GuestRun.bind (K' := 1050) (B' := dblN l) hr_ec fun u4 ans hu4 => ?_)).mono
    (by decide) (by omega) (fun _ _ h => h)
  subst hu4
  have hu4_pc : (writeHash u3 ans).pc = lfP 96 := by simp [writeHash_pc, hu3_pc]; decide
  have st4 : ColdSteps (writeHash u3 ans) 1 1 (lfDblSym.res.toState (writeHash u3 ans)) :=
    lfBlock lfDblSym (by decide) (writeHash u3 ans) hu4_pc trivial
  let u5 := lfDblSym.res.toState (writeHash u3 ans)
  have hu5_pc : u5.pc = SG_PC_dbl := rfl
  have hu5_ra : u5.getReg .x1 = lfP 97 := rfl
  have hu5_A : HoutAt u5 ans := by
    obtain ⟨w0, w1, w2, w3⟩ := writeHash_getMem_words u3 ans
    rw [hu3_12] at w0 w1 w2 w3
    intro j hj; change (writeHash u3 ans).getMem _ = _
    interval_cases j <;> simpa using (by first | exact w0 | exact w1 | exact w2 | exact w3)
  have hdbl := guest_dbl u5 hu5_pc l tree lf ans hl hlf
    (by change (writeHash u3 ans).getReg .x8 = _; rw [writeHash_getReg]; exact (hr_t_u3 _ (by decide)).trans I.regs.r8)
    (by change (writeHash u3 ans).getReg .x9 = _; rw [writeHash_getReg]; exact (hr_t_u3 _ (by decide)).trans I.regs.r9)
    (by change (writeHash u3 ans).getReg .x18 = _; rw [writeHash_getReg]; exact (hr_t_u3 _ (by decide)).trans I.regs.r18)
    (by change (writeHash u3 ans).getReg .x5 = _; rw [writeHash_getReg]; exact hu3_5)
    (by change (writeHash u3 ans).getReg .x10 = _; rw [writeHash_getReg]; exact hu3_10)
    (by change (writeHash u3 ans).getReg .x11 = _; rw [writeHash_getReg]; exact hu3_11)
    (by change (writeHash u3 ans).getReg .x12 = _; rw [writeHash_getReg]; exact hu3_12)
    hu5_A
  refine (GuestRun.andThen (c := 12) (GuestRun.steps st4 le_rfl hdbl) fun u6 nd ⟨hpc6, hnd6, hlf6, hr6, hm6⟩ => ?_).mono
    (by decide) (by omega) (fun _ _ h => h)
  have hu6_pc : u6.pc = lfP 97 := hpc6.trans (by rw [hu5_ra]; decide)
  have hu6_sp : u6.getReg .x2 = W F := (hr6 _ (by decide)).trans (by change (writeHash u3 ans).getReg .x2 = _; rw [writeHash_getReg]; exact (hr_t_u3 _ (by decide)).trans I.regs.r2)
  have st5 : ColdSteps u6 12 12 (lfExitSym.res.toState u6) :=
    lfBlock lfExitSym (by decide) u6 hu6_pc (by
      ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, lfExitSym.res, hu6_sp, W, bv_ofNat_add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega)))
  let u7 := lfExitSym.res.toState u6
  have hm_t_u7 : MemEqOutside [(0x1040, 0x1060), (0x1600, 0x1780)] t u7 := fun a ha => by
    change u6.getMem a = _
    have haH := ha (0x1040, 0x1060) (by simp)
    have haB := ha (0x1600, 0x1780) (by simp)
    rw [hm6 a (by simp [haH, haB])]
    change (writeHash u3 ans).getMem a = _
    have hne : ∀ o ∈ [0, 8, 16, 24], a ≠ ADDR_HOUT + W o := fun o ho heq => by
      subst heq; simp at ho; rcases ho with rfl | rfl | rfl | rfl <;>
        (simp only [ADDR_HOUT, W, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at haH; omega)
    rw [writeHash_getMem_ne u3 ans a
      (by rw [hu3_12]; simpa [W] using hne 0 (by simp))
      (by rw [hu3_12]; simpa [W] using hne 8 (by simp))
      (by rw [hu3_12]; simpa [W] using hne 16 (by simp))
      (by rw [hu3_12]; simpa [W] using hne 24 (by simp))]
    exact hm3_out a (by simp only [List.forall_mem_singleton]; rcases hbufl with hB | hB <;> rw [hB] <;> omega)
  have hsaved6 : Saved leafSave F s u6 := fun p hp => by
    have hlt : p.2 < 104 := by revert p; decide
    have hm' : u6.getMem (W (F + p.2)) = t.getMem (W (F + p.2)) :=
      hm_t_u7 (W (F + p.2)) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, W, BitVec.toNat_ofNat]; unfold VM_HI at hFlo; omega)
    exact hm'.trans (I.saved p hp)
  have hrest : ∀ p ∈ leafSave, u7.getReg p.1 = s.getReg p.1 := by
    intro p hp
    have hs := hsaved6 p hp
    simp only [leafSave, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      simp only [u7, Result.toState_getReg, lfExitSym.res, RegFile.get, E.eval, BinOp.eval, hu6_sp, W, BitVec.add_zero, bv_ofNat_add, Nat.add_zero]
      exact hs)
  have hu7_2 : u7.getReg .x2 = s.getReg .x2 := by
    simp only [u7, Result.toState_getReg, lfExitSym.res, RegFile.get, E.eval, BinOp.eval, hu6_sp, W, bv_ofNat_add, hsp]
  have hr_s_u7 : RegsPreserved callerClob s u7 := fun reg hreg => by
    by_cases h2 : reg = .x2
    · subst h2; exact hu7_2
    by_cases hin : reg ∈ leafSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hin
      exact hrest p hp
    · have hr7 : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x27] u6 u7 :=
        SymState.regsPreserved rfl u6 _
      have hr_u3_u6 : RegsPreserved callerClob u3 u6 :=
        ((writeHash_regsPreserved [] u3 ans).trans (SymState.regsPreserved (clob := [.x1]) rfl (writeHash u3 ans) _) (c := [.x1]) (by decide) (by decide)).trans hr6 (by decide) (fun _ h => h)
      have hnt : reg ∉ leafAll := fun h => by
        have hsub : ∀ r ∈ leafAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ leafSave.map Prod.fst := by decide
        rcases hsub reg h with h1 | h1 | h1
        exacts [hreg h1, h2 h1, hin h1]
      have hnr7 : reg ∉ ([Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x27] : List Reg) := fun h => by
        have hsub : ∀ r ∈ ([Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x27] : List Reg), r ∈ callerClob ∨ r = .x2 ∨ r ∈ leafSave.map Prod.fst := by decide
        rcases hsub reg h with h1 | h1 | h1
        exacts [hreg h1, h2 h1, hin h1]
      have hnr3 : reg ∉ ([Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x24] : List Reg) := fun h => by
        have hsub : ∀ r ∈ ([Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x24] : List Reg), r ∈ callerClob ∨ r ∈ leafSave.map Prod.fst := by decide
        rcases hsub reg h with h1 | h1
        exacts [hreg h1, hin h1]
      rw [hr7 reg hnr7, hr_u3_u6 reg hreg, hr_t_u3 reg hnr3, I.keep reg hnt]
  refine ⟨u7, 12, le_rfl, st5, ?_, hr_s_u7, fun a ha => ?_, hm_t_u7, hnd6, hlf6, fun hne j hj => ?_⟩
  · change u7.pc = _
    have hpc7 : u7.pc = u6.getMem (W (F + 0)) &&& ~~~1#64 := by
      simp only [u7, Result.toState_pc, lfExitSym.res, E.eval, BinOp.eval, hu6_sp, W, BitVec.add_zero, bv_ofNat_add, Nat.add_zero]; rfl
    rw [hpc7, hsaved6 (.x1, 0) (by decide)]
  · exact (hm_t_u7 a (by
      have h1 := ha (0x1000, 0x1060) (by simp)
      have h2 := ha (0x1600, 0x1780) (by simp)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans (I.mem a ha)
  · have hlo := hw hne
    exact (I.opened hne j hj).of_memEqOutside hm_t_u7
      (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, W, BitVec.toNat_ofNat]; omega)
      (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, W, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, W, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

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

/-! ### Low Layers (`l < 3`): `lf_one_chain_low`, `lf_step_low`, `guest_ht_leaf_low` -/

private theorem lf_one_chain_low {F l tree lf sv c : Nat} {cb : Word} {cs ds : List Nat} {es : List Node} {r a b : Nat} {s : MachineState}
    (hl3 : l < 3) (hlf : lf < 4096) (hc : c < htL l) (hR : TreeT.Rt l c r a b)
    (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x3600)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ds.getD c 0 < htW l)
    (hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l))
    (hpc : s.pc = lfP 26) (h : TreeT.LeafRegs s F l tree lf sv cb c)
    (hpre : TreeT.FoldPre s l tree c es) :
    GuestRun s (TreeT.oneChainM l tree lf cs ds es c) (3550 + 2 * r + b * (htW l - 1)) (htW l - 1) (fun u y =>
      u.pc = lfP 70 ∧ NodeRegs u .x10 .x11 .x12 y.1 ∧
      Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), TreeT.slotR sv c, (F - 32, F), (F + 104, F + 128)] s u ∧
      (sv ≠ 0 → NodeAt u (W (sv + 32 * c)) y.2) ∧
      (foldA l ≤ c → PairBlk u l tree es)) := by
  have hl : l < 4 := by omega
  obtain ⟨_, hL2, _, hW2, _⟩ := TreeT.htL_bd hl
  have hc22 : c < 22 := by omega
  have hpreRun := lf_chain_pre hl hlf hc (by omega) hF8 hFlo hFhi hcb hcs hpc h
  by_cases h0 : sv = 0
  · -- Single full run via `guest_open_pad_low` + `guestRun_ghost`
    have hfst : Prod.fst <$> TreeT.oneChainM l tree lf cs ds es c = TreeT.runM l tree lf c es 0 (htW l - 1) (startOf cs lf c) :=
      TreeT.oneChainM_fst l tree lf cs ds es c (by omega)
    have hmono : GuestRun s (pure () >>= fun _ => TreeT.oneChainM l tree lf cs ds es c) (2680 + (300 + r + b * (htW l - 1))) (0 + (htW l - 1))
        (fun u y => u.pc = lfP 70 ∧ NodeRegs u .x10 .x11 .x12 y.1 ∧
          Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), TreeT.slotR sv c, (F - 32, F), (F + 104, F + 128)] s u ∧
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
            Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), TreeT.slotR sv c, (F - 32, F), (F + 104, F + 128)] s u ∧
            (foldA l ≤ c → PairBlk u l tree es)) := by
        rw [hfst]
        refine (GuestRun.steps stG le_rfl hop).mono (by omega) le_rfl fun u fin ⟨hpc', hnd', hret', hpb'⟩ => ?_
        have hfrG : Fr callerClob [] u1 u2 := ⟨(SymState.regsPreserved (clob := [.x1, .x14, .x15, .x16, .x17]) rfl u1 _).mono (by decide), fun _ _ => rfl⟩
        have hfr_u : Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0)] u2 u := ⟨hret'.2.1, hret'.2.2⟩
        have hfr_all : Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), TreeT.slotR sv c, (F - 32, F), (F + 104, F + 128)] s u :=
          (hfr1.weaken (fun _ h => h) (by simp [FtsOwn.Sub]; omega)).trans
            ((hfrG.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
              (hfr_u.weaken (fun _ h => h) (by simp [FtsOwn.Sub])))
        exact ⟨hpc'.trans (by change (lfP 70) &&& ~~~1#64 = _; decide), hnd', hfr_all, hpb'⟩
      exact (guestRun_ghost (0 : Node) hrun_fst).mono le_rfl le_rfl fun u y ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, h2, h3, fun hne => absurd h0 hne, h4⟩
    simpa only [pure_bind] using hmono.mono (by omega) (by omega) (fun _ _ h => h)
  · -- Two split runs (`+40..64`) via `hyb_run_fold` with mid-node save at `sv + 32 * c`
    obtain ⟨hsvlo, hwd⟩ := hw h0
    set d := ds.getD c 0
    have hd : d ≤ htW l - 1 := by omega
    have hsplit : b * (htW l - 1 - d) + b * d = b * (htW l - 1) := by rw [← Nat.mul_add, Nat.sub_add_cancel hd]
    have hmono : GuestRun s (pure () >>= fun _ => TreeT.oneChainM l tree lf cs ds es c)
        (2680 + (390 + (60 + r + b * (htW l - 1 - d)) + (330 + (60 + r + b * d) + 30))) (0 + ((htW l - 1 - d) + d))
        (fun u y => u.pc = lfP 70 ∧ NodeRegs u .x10 .x11 .x12 y.1 ∧
          Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), TreeT.slotR sv c, (F - 32, F), (F + 104, F + 128)] s u ∧
          (sv ≠ 0 → NodeAt u (W (sv + 32 * c)) y.2) ∧ (foldA l ≤ c → PairBlk u l tree es)) := by
      refine GuestRun.bind hpreRun fun u1 _ ⟨hpc1, hnd1, h13_1, hfr1⟩ => ?_
      rw [if_neg h0] at hpc1
      have R1 := h.keep hfr1.1
      have hdig1 : u1.getMem (ADDR_WOTS_DIGS + W (8 * c)) = W d := by
        rw [hfr1.2 _ (by simp only [List.forall_mem_singleton, ADDR_WOTS_DIGS, W, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_HI at hFlo; omega)]
        exact hwd c hc
      have he_dig : (W c <<< 3 + 4704#64 : Word) = ADDR_WOTS_DIGS + W (8 * c) := by
        rw [W, TreeT.shl_ofNat, BitVec.add_comm, Nat.mul_comm c]; rfl
      have he_sub : (W (htW l - 1) - W d : Word) = W (htW l - 1 - d) := bv_ofNat_sub hd (by omega)
      have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
      have stC1 : ColdSteps u1 13 13 (lfC1Sym.res.toState u1) :=
        lfBlockNA lfC1Sym (by decide) u1 hpc1 (by
          ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, lfC1Sym.res, R1.r2, R1.r27, W, hsh3, shl_nat, bv_ofNat_add, Nat.reducePow]
          repeat
            first
            | constructor
            | exact safe8 (by omega) (by omega) (Or.inl (by omega))
            | exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega))
            | (rw [ne_eq, ofNat_inj (by omega) (by omega)]; unfold VM_HI at hFlo; omega))
      let u2 := lfC1Sym.res.toState u1
      have hfrC1 : Fr callerClob [(F + 104, F + 128)] u1 u2 := by
        refine ⟨(SymState.regsPreserved (clob := [.x1, .x5, .x6, .x7, .x14, .x15, .x16, .x17]) rfl u1 _).mono (by decide), ?_⟩
        apply SymState.memEqOutside u1 _
        intro kv hkv a ha
        have ha' := ha _ List.mem_cons_self
        simp only [lfC1Sym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;> rintro rfl <;>
          simp only [Addr.eval, E.eval, R1.r2, W, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at ha' <;> omega
      have hqF : ∀ i j : Nat, i < 128 → j < 128 → i ≠ j → W F + W i ≠ W F + W j := fun i j hi hj hij => by
        rw [W, W, W, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ne_eq, ofNat_inj (by omega) (by omega)]; omega
      have hu2_104 : u2.getMem (W (F + 104)) = packHdr0 0 KIND_F_HT l lf c 0 0 := by
        rw [← h13_1, W, BitVec.ofNat_add]
        simp only [u2, Result.toState_getMem, lfC1Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, R1.r2, R1.r21, R1.r27, W]
        have h1 : W F + 104#64 ≠ W F + 120#64 := hqF 104 120 (by omega) (by omega) (by omega)
        have h2 : W F + 104#64 ≠ W F + 112#64 := hqF 104 112 (by omega) (by omega) (by omega)
        simp only [W] at h1 h2; simp [h1, h2]
      have hu2_112 : u2.getMem (W (F + 112)) = W d := by
        rw [W, BitVec.ofNat_add]
        simp only [u2, Result.toState_getMem, lfC1Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, R1.r2, R1.r21, R1.r27, hsh3, he_dig, hdig1, W]
        have h1 : W F + 112#64 ≠ W F + 120#64 := hqF 112 120 (by omega) (by omega) (by omega)
        simp only [W] at h1; simp [h1]
      have hu2_120 : u2.getMem (W (F + 120)) = W (htW l - 1 - d) := by
        rw [W, BitVec.ofNat_add]
        simp only [u2, Result.toState_getMem, lfC1Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, R1.r2, R1.r21, R1.r27, hsh3, he_dig, hdig1, he_sub, W]
        simp
      have hargs2 : ChainArgs u2 l tree lf c 0 (htW l - 1 - d) (startOf cs lf c) :=
        ⟨hnd1, h13_1, R1.r9, rfl,
         by simp only [u2, Result.toState_getReg, lfC1Sym.res, RegFile.get, E.eval, BinOp.eval, R1.r21, R1.r27, hsh3, he_dig, hdig1, he_sub, W],
         rfl⟩
      have hpre2 : TreeT.FoldPre u2 l tree c es :=
        (hpre.keep hl (hfr1.1 _ (by decide)) hfr1.2 (by simp; unfold VM_HI at hFlo; omega)).keep hl
          (hfrC1.1 _ (by decide)) hfrC1.2 (by simp; unfold VM_HI at hFlo; omega)
      have hrun1 := hyb_run_fold u2 rfl l tree lf c 0 (htW l - 1 - d) (startOf cs lf c) es hR hl hc (by omega) hargs2 hpre2
      have hstep1 : GuestRun u1 (TreeT.runM l tree lf c es 0 (htW l - 1 - d) (startOf cs lf c)) (390 + (60 + r + b * (htW l - 1 - d))) (htW l - 1 - d)
          (fun u3 mid => u3.pc = lfP 53 ∧ NodeRegs u3 .x10 .x11 .x12 mid ∧
            Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), (F + 104, F + 128)] u1 u3 ∧
            u3.getMem (W (F + 104)) = packHdr0 0 KIND_F_HT l lf c 0 0 ∧
            u3.getMem (W (F + 112)) = W d ∧
            u3.getMem (W (F + 120)) = W (htW l - 1 - d) ∧
            TreeT.FoldPre u3 l tree c es) := by
        refine (GuestRun.steps stC1 le_rfl hrun1).mono le_rfl le_rfl fun u3 mid ⟨hpc3, hnd3, hret3, hpb3⟩ => ?_
        have hfr3 : Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0)] u2 u3 := ⟨hret3.2.1, hret3.2.2⟩
        have hmF : ∀ off < 128, u3.getMem (W (F + off)) = u2.getMem (W (F + off)) := fun off hoff =>
          hret3.2.2 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, W, BitVec.toNat_ofNat]; unfold VM_HI at hFlo; omega)
        have hpre3 : TreeT.FoldPre u3 l tree c es := fun hge => by
          obtain ⟨o1, o2⟩ := hpre2 hge
          refine ⟨o1, ?_⟩
          split_ifs at o2 ⊢
          · exact TreeT.endsKeep hl o2 (hret3.2.1 _ (by decide)) hret3.2.2 (by simp)
          · exact hpb3 hge
        exact ⟨hpc3.trans (by change (lfP 53) &&& ~~~1#64 = _; decide), hnd3,
          (hfrC1.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans (hfr3.weaken (fun _ h => h) (by simp [FtsOwn.Sub])),
          (hmF 104 (by omega)).trans hu2_104, (hmF 112 (by omega)).trans hu2_112, (hmF 120 (by omega)).trans hu2_120, hpre3⟩
      unfold TreeT.oneChainM
      refine GuestRun.bind hstep1 (K' := 330 + (60 + r + b * d) + 30) (B' := d) fun u3 mid ⟨hpc3, hnd3, hfr3, hu3_104, hu3_112, hu3_120, hpre3⟩ => ?_
      have R3 := R1.keep hfr3.1
      have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
      have he_sv : (W sv + W c <<< 5 : Word) = W (sv + 32 * c) := by
        rw [W, W, TreeT.shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm c]; rfl
      have stC2 : ColdSteps u3 11 11 (lfC2Sym.res.toState u3) :=
        lfBlockNA lfC2Sym (by decide) u3 hpc3 (by
          ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, lfC2Sym.res, R3.r2, R3.r19, R3.r27, hsh5, he_sv, W, BitVec.add_zero, bv_ofNat_add]
          repeat
            first
            | constructor
            | exact safe8 (by omega) (by omega) (Or.inl (by omega))
            | exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega))
            | (rw [ne_eq, ofNat_inj (by omega) (by omega)]; unfold VM_HI at hFlo; omega))
      let u4 := lfC2Sym.res.toState u3
      have hfrC2 : Fr callerClob [(sv + 32 * c, sv + 32 * c + 32)] u3 u4 := by
        refine ⟨(SymState.regsPreserved (clob := [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17]) rfl u3 _).mono (by decide), ?_⟩
        apply SymState.memEqOutside u3 _
        intro kv hkv a ha
        have ha' := ha _ List.mem_cons_self
        simp only [lfC2Sym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;> rintro rfl <;>
          simp only [Addr.eval, E.eval, BinOp.eval, R3.r19, R3.r27, hsh5, he_sv, W, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at ha' <;> omega
      have hnd_sv4 : NodeAt u4 (W (sv + 32 * c)) mid := by
        have hqS : ∀ i j : Nat, i < 32 → j < 32 → i ≠ j → W (sv + 32 * c) + W i ≠ W (sv + 32 * c) + W j := fun i j hi hj hij => by
          rw [W, W, W, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ne_eq, ofNat_inj (by omega) (by omega)]; omega
        have h08 : W (sv + 32 * c) ≠ W (sv + 32 * c) + 8#64 := by simpa [W] using hqS 0 8 (by omega) (by omega) (by omega)
        have h016 : W (sv + 32 * c) ≠ W (sv + 32 * c) + 16#64 := by simpa [W] using hqS 0 16 (by omega) (by omega) (by omega)
        have h816 : W (sv + 32 * c) + 8#64 ≠ W (sv + 32 * c) + 16#64 := by simpa [W] using hqS 8 16 (by omega) (by omega) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · simp only [u4, Result.toState_getMem, lfC2Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, R3.r19, R3.r27, hsh5, he_sv, BitVec.add_zero, h08, h016, if_false, if_true, hnd3.1]
        · simp only [u4, Result.toState_getMem, lfC2Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, R3.r19, R3.r27, hsh5, he_sv, h816, if_false, if_true, hnd3.2.1]
        · simp only [u4, Result.toState_getMem, lfC2Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, R3.r19, R3.r27, hsh5, he_sv, if_true, hnd3.2.2]
      have hargs4 : ChainArgs u4 l tree lf c (htW l - 1 - d) d mid := by
        have h13 : u4.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
          simp only [u4, Result.toState_getReg, lfC2Sym.res, RegFile.get, E.eval, BinOp.eval, R3.r2, W, bv_ofNat_add]; exact hu3_104
        have h15 : u4.getReg .x15 = W (htW l - 1 - d) := by
          simp only [u4, Result.toState_getReg, lfC2Sym.res, RegFile.get, E.eval, BinOp.eval, R3.r2, W, bv_ofNat_add]; exact hu3_120
        have h16 : u4.getReg .x16 = W d := by
          simp only [u4, Result.toState_getReg, lfC2Sym.res, RegFile.get, E.eval, BinOp.eval, R3.r2, W, bv_ofNat_add]; exact hu3_112
        exact ⟨hnd3, h13, R3.r9, h15, h16, rfl⟩
      have hpre4 : TreeT.FoldPre u4 l tree c es :=
        hpre3.keep hl (hfrC2.1 _ (by decide)) hfrC2.2 (by simp; omega)
      have hrun2 := hyb_run_fold u4 rfl l tree lf c (htW l - 1 - d) d mid es hR hl hc (by omega) hargs4 hpre4
      have hrun2' : GuestRun u3 (TreeT.runM l tree lf c es (htW l - 1 - d) d mid >>= fun fin => pure (fin, mid))
          (330 + (60 + r + b * d) + 30) d (fun u y => u.pc = lfP 70 ∧ NodeRegs u .x10 .x11 .x12 y.1 ∧
            Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), TreeT.slotR sv c, (F - 32, F), (F + 104, F + 128)] s u ∧
            (sv ≠ 0 → NodeAt u (W (sv + 32 * c)) y.2) ∧ (foldA l ≤ c → PairBlk u l tree es)) := by
        have hbind := GuestRun.bind (GuestRun.steps stC2 le_rfl hrun2) (f := fun fin => pure (fin, mid)) (K' := 30) (B' := 0)
          (Q := fun u y => u.pc = lfP 70 ∧ NodeRegs u .x10 .x11 .x12 y.1 ∧
            Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), TreeT.slotR sv c, (F - 32, F), (F + 104, F + 128)] s u ∧
            (sv ≠ 0 → NodeAt u (W (sv + 32 * c)) y.2) ∧ (foldA l ≤ c → PairBlk u l tree es))
          fun u5 fin ⟨hpc5, hnd5, hret5, hpb5⟩ => by
            have hu5_pc : u5.pc = lfP 64 := hpc5.trans (by change (lfP 64) &&& ~~~1#64 = _; decide)
            have stC3 : ColdSteps u5 1 1 (lfC3Sym.res.toState u5) := lfBlock lfC3Sym (by decide) u5 hu5_pc trivial
            let u6 := lfC3Sym.res.toState u5
            have hfr5 : Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0)] u4 u5 := ⟨hret5.2.1, hret5.2.2⟩
            have hfr6 : Fr callerClob [] u5 u6 := ⟨(SymState.regsPreserved (clob := []) rfl u5 _).mono (by decide), fun _ _ => rfl⟩
            have hfr_all : Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0), TreeT.slotR sv c, (F - 32, F), (F + 104, F + 128)] s u6 := by
              have hslot : TreeT.slotR sv c = (sv + 32 * c, sv + 32 * c + 32) := by simp [TreeT.slotR, h0]
              rw [hslot]
              exact (hfr1.weaken (fun _ h => h) (by simp [FtsOwn.Sub]; omega)).trans
                ((hfr3.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
                  ((hfrC2.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
                    ((hfr5.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
                      (hfr6.weaken (fun _ h => h) (by simp [FtsOwn.Sub])))))
            have hnd_sv6 : NodeAt u6 (W (sv + 32 * c)) mid :=
              hnd_sv4.of_memEqOutside hret5.2.2
                (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, W, BitVec.toNat_ofNat]; omega)
                (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, W, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
                (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, W, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            exact GuestRun.steps stC3 le_rfl (GuestRun.ret ⟨rfl, hnd5, hfr_all, fun _ => hnd_sv6, hpb5⟩)
        exact hbind.mono (by omega) (by omega) fun _ _ h => h
      exact hrun2'
    simpa only [pure_bind, Nat.zero_add, Nat.sub_add_cancel hd] using hmono.mono (by omega) le_rfl fun _ _ h => h

private theorem lf_step_low {F l tree lf sv : Nat} {cb : Word} (cs ds : List Nat) (s : MachineState)
    (hl3 : l < 3) (hlf : lf < 4096)
    (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x3600)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l)
    (hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l))
    (i : Nat) (xs : List (Node × Node)) (t : MachineState) (hi : i < htL l)
    (I : ColdLeafInv F l tree lf sv cb s [] i xs t) (es : List Node)
    (hes : foldA l ≤ i → es = (xs.map Prod.fst).take (foldA l)) {r a b : Nat} (hR : TreeT.Rt l i r a b) :
    GuestRun t (TreeT.oneChainM l tree lf cs ds es i) (3850 + 2 * r + b * (htW l - 1)) (htW l - 1)
      (fun u y => ColdLeafInv F l tree lf sv cb s [] (i + 1) (xs ++ [y]) u) := by
  have hl : l < 4 := by omega
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := TreeT.htL_bd hl
  have pre : TreeT.FoldPre t l tree i es := fun h => by rw [hes h]; exact I.pre hl h
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have sR : sv = 0 ∧ TreeT.saveR sv (htL l) = (0, 0) ∧ TreeT.slotR sv i = (0, 0) ∨
      0x2000 ≤ sv ∧ TreeT.saveR sv (htL l) = (sv, sv + 32 * htL l) ∧ TreeT.slotR sv i = (sv + 32 * i, sv + 32 * i + 32) := by
    by_cases h0 : sv = 0
    · left; simp [TreeT.saveR, TreeT.slotR, h0]
    · right; simp [TreeT.saveR, TreeT.slotR, h0, (hw h0).1]
  have hmemI : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), TreeT.saveR sv (htL l), (F - 32, F + 128)] s t := I.mem
  have hcs_t : CoefAt t cb cs := TreeT.coef_keep hmemI hcs hcb (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> unfold VM_HI at hFlo <;> omega)
  have hw_t : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs t ds (htL l) := fun h0 =>
    ⟨(hw h0).1, TreeT.wdigs_keep hmemI (hw h0).2 hL2 (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> unfold VM_HI at hFlo <;> omega)⟩
  have hrun := lf_one_chain_low hl3 hlf hi hR hF8 hFlo hFhi hsv8 hsv hcb hcs_t (hds i) hw_t (by rw [I.pc, if_pos hi]) I.regs pre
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
    rcases sR with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> omega
  have hlen := I.len
  refine ⟨v, 10, le_rfl, st, p2,
    ⟨(k _ (by decide)).trans R.r2, (k _ (by decide)).trans R.r8, (k _ (by decide)).trans R.r9,
     (k _ (by decide)).trans R.r18, (k _ (by decide)).trans R.r19, (k _ (by decide)).trans R.r20,
     (k _ (by decide)).trans R.r21, (k _ (by decide)).trans R.r22, x27⟩,
    by simp [hlen], ?_,
    (I.keep.trans hfr1.1 (fun _ h => h) (by decide)).trans hfr2.1 (fun _ h => h) (by decide),
    fun a ha => ?_, fun p hp => ?_, fun j hj => ?_, fun n h1 h2 h3 => ?_, fun h0 j hj => ?_, fun h => ?_⟩
  · rw [x24, hfr1.1 .x24 (by decide), I.hi, List.map_append, List.map_singleton]
    simp only [W]
    rw [← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega), List.length_map, hlen]
  · have ha' := ha
    simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [M a (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] at ha' <;> omega), I.mem a ha]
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
  · have hlo := (hw h0).1
    rw [TreeT.getD_snoc _ _ _ _ (by omega), hlen]
    split_ifs with hlt
    · obtain ⟨o0, o8, o16⟩ := I.opened h0 j hlt
      refine ⟨?_, ?_, ?_⟩ <;> rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; unfold VM_HI at hFlo; omega) (by natw; omega)] <;> assumption
    · obtain rfl : j = i := by omega
      exact (o1 h0).of_memEqOutside hfr2.2 (by simp only [List.forall_mem_singleton]; natw; omega)
        (by simp only [List.forall_mem_singleton]; natw; omega) (by simp only [List.forall_mem_singleton]; natw; omega)
  · have e : (((xs ++ [y]).map Prod.fst).take (foldA l)) = es := by
      rw [hes (by omega), List.map_append, List.take_append_of_le_length (by rw [List.length_map]; omega)]
    rw [e]
    exact TreeT.pairKeep hl (oP (by omega)) hfr2.2 (by simp only [List.forall_mem_singleton]; omega)

/-- Cold guest `CODE_SG_ht_leaf` for layers `l < 3`: `116,000` cycle budget, `htL l * (htW l - 1) + 1 + dblN l` blocks. -/
theorem guest_ht_leaf_low (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf)
    (l tree lf : Nat) (cs ds : List Nat) (cb : Word) (sv : Nat) (hl3 : l < 3)
    (hlf : lf < htN l) (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (hds : ∀ c, ds.getD c 0 < htW l) (hsv : sv = 0 ∨ sv = slotA (1 + htChainOff l) ∧ WDigs s ds (htL l))
    (hsp : StackOK s 160) (hvm_sp : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = W l) (ha1 : s.getReg .x11 = W tree)
    (ha2 : s.getReg .x12 = W lf) (ha3 : s.getReg .x13 = W sv)
    (ha4 : s.getReg .x14 = W (htL l)) (ha5 : s.getReg .x15 = W (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    GuestRun s (htLeafM l tree lf cs ds) 116000 (htL l * (htW l - 1) + 1 + dblN l) (fun u r =>
      Ret s u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0),
        if sv = 0 then (0, 0) else (sv, sv + 32 * htL l), stk s 160] ∧
      NodeRegs u .x10 .x11 .x12 r.1 ∧ InLeaf l r.1 ∧
      (sv ≠ 0 → ∀ c < htL l, NodeAt u (W (sv + 32 * c)) (r.2.getD c 0))) := by
  have hl : l < 4 := by omega
  obtain ⟨hL1, hL2, hW1, hW2, hA, -⟩ := TreeT.htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hN := TreeT.htN_bd hl
  have hso : htChainOff l + htL l ≤ 132 := by interval_cases l <;> decide
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = W (F + 128) := by rw [← hF, W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hF] at sp8 splo sphi hvm_sp
  have hsv8 : sv % 8 = 0 := by rcases hsv with rfl | ⟨rfl, _⟩ <;> (try simp only [slotA]) <;> omega
  have hsvh : sv + 704 ≤ 0x3600 := by rcases hsv with rfl | ⟨rfl, _⟩ <;> (try simp only [slotA]) <;> omega
  have hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l) := by
    rcases hsv with rfl | ⟨rfl, h⟩
    · exact fun h => absurd rfl h
    · exact fun _ => ⟨by simp only [slotA]; omega, h⟩
  obtain ⟨t, stP, p1, R1, x24, r1, m1, S1, z1⟩ := lf_prol s hpc hx2 (by omega) (by omega) sphi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : ColdLeafInv F l tree lf sv cb s [] 0 [] t := by
    refine ⟨by rw [p1, if_pos (by omega)], R1, rfl, x24, r1, m1.mono fun a ha => ?_, S1,
      fun _ h => absurd h (by omega), fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun _ _ h => absurd h (by omega), fun h => absurd h (by omega)⟩
    simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    omega
  have step := lf_step_low (F := F) (l := l) (tree := tree) (lf := lf) (sv := sv) (cb := cb) cs ds s hl3 (by omega) (by omega) (by omega) sphi hsv8 hsvh hcb hcs hds hw
  let f1 : Nat → OracleComp HashSpec (Node × Node) := fun c => do
    let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
    let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × Node) := fun es c => do
    let mid ← foldChainM l tree lf c es 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
    let fin ← foldChainM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)
  have e1 : ∀ c < foldA l, f1 c = TreeT.oneChainM l tree lf cs ds [] c := fun c hc => by simp only [f1, TreeT.oneChainM, TreeT.runM, if_pos hc]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = TreeT.oneChainM l tree lf cs ds es c := fun es c hc => by simp only [f2, TreeT.oneChainM, TreeT.runM, if_neg (Nat.not_lt.2 hc)]
  have loop1 := GuestRun.seq (f := f1) (n := foldA l) (K := 3850 + 2 * 35 + 23 * (htW l - 1)) (B := htW l - 1)
    (ColdLeafInv F l tree lf sv cb s [])
    (fun i xs u hi _ I => by rw [e1 i hi]; exact step i xs u (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)) I0
  have num : 30 * 167 + foldA l * (3850 + 2 * 35 + 23 * (htW l - 1)) +
        ((3850 + 2 * 222 + 28 * (htW l - 1) + 2 * (3850 + 2 * 47 + 28 * (htW l - 1))) + 1800) ≤ 116000 ∧
      foldA l * (htW l - 1) + (2 + 1) * (htW l - 1) = htL l * (htW l - 1) := by interval_cases l <;> decide
  have e : htLeafM l tree lf cs ds = seqM f1 (foldA l) 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 (foldA l) >>= fun ys =>
      hQuery (wireFoldLeaf l tree lf (ys.map Prod.fst)) >>= fun ans => Scheme.Fold.leafFinM l tree lf ans >>= fun nd => pure (nd, (xs ++ ys).map Prod.snd) := rfl
  rw [e]
  refine (GuestRun.steps stP le_rfl (GuestRun.bind loop1
      (K' := (3850 + 2 * 222 + 28 * (htW l - 1) + 2 * (3850 + 2 * 47 + 28 * (htW l - 1))) + 1800)
      (B' := (2 + 1) * (htW l - 1) + (1 + dblN l)) fun t1 ws ⟨_, I1⟩ => ?_)).mono (by omega) (by omega) (fun _ _ h => h)
  have hes : (ws.map Prod.fst).take (foldA l) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
  let J := fun i xs u => ColdLeafInv F l tree lf sv cb s [] i xs u ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst
  have step2 : ∀ {r a b : Nat} i xs u, i < htL l → J i xs u → TreeT.Rt l i r a b →
      GuestRun u (f2 (ws.map Prod.fst) i) (3850 + 2 * r + b * (htW l - 1)) (htW l - 1) fun v y => J (i + 1) (xs ++ [y]) v := fun i xs u hi ⟨I, h1, h2⟩ hR => by
    rw [e2 _ i h1]
    exact (step i xs u hi I _ (fun _ => h2.symm) hR).mono le_rfl le_rfl fun v y I' =>
      ⟨I', by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩
  have loop2 := guestRun_seq_first (f := f2 (ws.map Prod.fst)) (Inv := J) (htL l) 2 (foldA l) ws t1 (by omega) I1.len
    (step2 (foldA l) ws t1 (by omega) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
    (fun j bs u hgt hj _ Ij => step2 j bs u hj Ij (Or.inr (Or.inr ⟨hgt, rfl, rfl, rfl⟩)))
  refine GuestRun.bind loop2 (K' := 1800) (B' := 1 + dblN l) fun u ys ⟨_, I, _, _⟩ => ?_
  have hys : (ws ++ ys).drop (foldA l) = ys := by rw [← I1.len, List.drop_left]
  have tail := guestRun_map (fun nd => (nd, (ws ++ ys).map Prod.snd))
    (lf_tail s hl (by omega) (by omega) (by omega) sphi hsvh (fun h => (hw h).1) hx2 (ws ++ ys) u I)
  rw [map_eq_bind_pure_comp, bind_assoc, hys] at tail
  refine tail.mono le_rfl le_rfl fun v r ⟨nd, ⟨q1, q2, q3, _, q4, qi, q5⟩, hr⟩ => ?_
  subst hr
  refine ⟨⟨q1, q2, q3.mono fun a ha => ?_⟩, q4, qi, fun h0 c hc => ?_⟩
  · simp only [stk, hF, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, by have := ha.2.2.2.2; omega⟩
  · have he : ((ws ++ ys).map Prod.snd).getD c 0 = ((ws ++ ys).getD c 0).2 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (ws ++ ys)[c]? <;> rfl
    rw [he]; exact q5 h0 c hc

/-! ### Layer 3 Sparse Leaf (`l = 3`): `guest_ht_leaf_sparse` -/

abbrev SparseHist := List (Node × List Node)
def withoutSlots (xs : SparseHist) : List (Node × Node) := xs.map fun y => (y.1, y.1)
def sparseLeafArea (lf : Nat) : Nat × Nat := (SparseAt.addr lf 0 0, SparseAt.addr (lf + 1) 0 0)
def validHist (x : Node × List Node) : Prop := ∀ n ∈ x.2, InChain n
def SparseSlotsAt (t : MachineState) (lf : Nat) (cache : Sparse.Slots) : Prop :=
  ∀ c < htL 3, ∀ k < 7, InChain (Sparse.read cache c k) ∧ Nd t (SparseAt.addr lf c k) (Sparse.read cache c k)

private theorem withoutSlots_fst (xs : SparseHist) : (withoutSlots xs).map Prod.fst = xs.map Prod.fst := by
  rw [withoutSlots, List.map_map]; rfl

private theorem save_in (run : Sparse.Run) (h : ∀ j n x, InChain x → Leaves InChain (run j n x))
    (x : Node) (hx : InChain x) : Leaves validHist (Sparse.saveM run x) := by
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
    (hes : foldA 3 ≤ i → es = (xs.map Prod.fst).take (foldA 3)) {r a b : Nat} (hR : TreeT.Rt 3 i r a b) :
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
      fun a ha => ?_, fun p hp => ?_, fun j hj => ?_, fun n h1 h2 h3 => ?_, fun h => absurd rfl h, fun h => ?_⟩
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
    (h : GuestRun t (seqM f n i) K B P) (r : ∀ j, Leaves validHist (f j)) :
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
  have check1 : ∀ i, Leaves validHist (spLowSave lf cs i) := fun i =>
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
  have step2 : ∀ {r a b : Nat} i xs u, i < htL 3 → J i xs u → TreeT.Rt 3 i r a b →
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
  have check2 : ∀ i, Leaves validHist (spHighSave lf cs (ws.map Prod.fst) i) := fun i =>
    save_in (foldChainM 3 0 lf i (ws.map Prod.fst)) (fun j n => foldChain_in 3 0 lf i (ws.map Prod.fst) n j) (startOf cs lf i) (start_in cs lf i)
  exact (validLoop loop2_raw check2).mono le_rfl le_rfl fun _ _ ⟨⟨_, I, _, _⟩, h⟩ => ⟨I, h⟩

/-- Cold guest `CODE_SG_ht_leaf` for layer 3 (`Sparse.leafM lf cs`): `210,000` cycle budget, `926` blocks. -/
theorem guest_ht_leaf_sparse (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf)
    (lf : Nat) (cs : List Nat) (cb : Word) (hlf : lf < htN 3) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hsp : StackOK s 160) (hvm_sp : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = 3#64) (ha1 : s.getReg .x11 = 0#64)
    (ha2 : s.getReg .x12 = W lf) (ha3 : s.getReg .x13 = 0#64) (ha4 : s.getReg .x14 = W (htL 3))
    (ha5 : s.getReg .x15 = W (htW 3 - 1)) (ha6 : s.getReg .x16 = cb) :
    GuestRun s (Sparse.leafM lf cs) 210000 926 (fun u r =>
      Ret s u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), sparseLeafArea lf, stk s 160] ∧
      NodeRegs u .x10 .x11 .x12 r.1.1 ∧ InLeaf 3 r.1.1 ∧ SparseSlotsAt u lf r.2) := by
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
      fun h => absurd rfl h, fun h => absurd h (by decide)⟩, fun _ h => absurd h (by omega)⟩
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    omega
  have loop1 := cold_low_loop cs s hlf (by omega) (by omega) sphi hcb hcs t I0
  have eq : Sparse.leafM lf cs = (seqM (spLowSave lf cs) (foldA 3) 0 >>= fun ws =>
      seqM (spHighSave lf cs (ws.map Prod.fst)) 3 (foldA 3) >>= fun ys =>
      hQuery (wireFoldLeaf 3 0 lf (ys.map Prod.fst)) >>= fun ans => Scheme.Fold.leafFinM 3 0 lf ans >>= fun nd =>
      pure ((nd, (ws ++ ys).map Prod.fst), (ws ++ ys).map Prod.snd)) := rfl
  rw [eq]
  refine (GuestRun.steps stP le_rfl (GuestRun.bind loop1
      (K' := ((7930 + 6 * 222 + 28 * 42) + 2 * (7930 + 6 * 47 + 28 * 42)) + 1800)
      (B' := 3 * 42 + (1 + dblN 3)) fun t1 ws ⟨I1, rw1⟩ => ?_)).mono (by decide) (by decide) (fun _ _ h => h)
  have loop2 := cold_high_loop cs s hlf (by omega) (by omega) sphi hcb hcs t1 ws I1
  refine GuestRun.bind loop2 (K' := 1800) (B' := 1 + dblN 3) fun u ys ⟨I, rw2⟩ => ?_
  have hys : ((withoutSlots (ws ++ ys)).drop (foldA 3)).map Prod.fst = ys.map Prod.fst := by
    rw [List.map_drop, withoutSlots_fst, ← List.map_drop, ← I1.len, List.drop_left]
  have tail := guestRun_map (fun nd => ((nd, (ws ++ ys).map Prod.fst), (ws ++ ys).map Prod.snd))
    (lf_tail s (by decide) (by omega) (by omega) (by omega) sphi (by decide) (fun h => absurd rfl h) hx2 (withoutSlots (ws ++ ys)) u I.inv)
  rw [map_eq_bind_pure_comp, bind_assoc, hys] at tail
  refine tail.mono le_rfl le_rfl fun v r ⟨nd, ⟨q1, q2, q3, q3t, q4, qi, _⟩, hr⟩ => ?_
  subst hr
  refine ⟨⟨q1, q2, q3.mono fun a ha => ?_⟩, q4, qi, fun j hj k hk => ?_⟩
  · simp only [stk, hF, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, TreeT.saveR, if_true] at ha ⊢
    refine ⟨ha.2.2.2.1, ha.1, ha.2.1, ha.2.2.1, by omega, by have := ha.2.2.2.2; omega⟩
  · have e : ((ws ++ ys).map Prod.snd).getD j [] = ((ws ++ ys).getD j (0, [])).2 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases (ws ++ ys)[j]? <;> rfl
    change InChain (Sparse.read ((ws ++ ys).map Prod.snd) j k) ∧ Nd v _ (Sparse.read ((ws ++ ys).map Prod.snd) j k)
    unfold Sparse.read; rw [e]
    have hmem : (ws ++ ys).getD j (0, []) ∈ ws ++ ys := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [I.len]; exact hj)]
      exact List.getElem_mem ..
    have valid : validHist ((ws ++ ys).getD j (0, [])) := (List.mem_append.mp hmem).elim (rw1 _) (rw2 _)
    change j < 22 at hj
    exact ⟨getD_in zero_chain valid k, (I.slots j hj k hk).frame q3t (by unfold SparseAt.addr; omega)
      (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, SparseAt.addr]; omega)⟩

end ShrincsGolfCandidate.S2769.Machine.TreeCold
