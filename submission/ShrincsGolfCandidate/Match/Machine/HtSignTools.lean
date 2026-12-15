import ShrincsGolfCandidate.Match.Machine.HtSignSearch
import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldRun
import ShrincsGolfCandidate.Match.Machine.TreeColdSearch
import ShrincsGolfCandidate.Match.Machine.TreeLeaf
import ShrincsGolfCandidate.Match.Machine.NatInst

set_option Elab.async false

/-! # `ht_sign` tools (PR 898 port, cold guest)

898's `HtSignTools` (= base) plus the cold forms used by the ported `HtSign*` / `HtOpen*` files:
- `hs_cold`, `hs_cold'`, `ho_cold`: `hs_steps` / `hs_steps'` / `ho_steps` as `ColdSteps` (the cold range is checked by `decide`);
- `accS0`, `accS`, `sav8`: `accN0` / `accN` / `av8` as `safeAccessValid` (the VM-window side condition is an autoParam);
- `GuestRun.hash`, `GuestRun.done`, `GuestRun.map'`, `GuestRun.inv`: the `SimRun` tools of 898's proofs, for `GuestRun`.
`GuestRun s p K B P` stands for 898's `SimRun signImage s p M (fun t r c => P t r ∧ Cost c K' B)` with `K ≈ 30 K'`. -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.Open3 (GuestRun)

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Field routines in the hybrid sign image (`[Fact NatField]` until FTS-N2 lands `SgNat.fieldAt_nat`). -/
theorem fieldSG [h : Fact TreeCold.NatField] : FieldAt SgVm.emuSignImage SgVm.NAT_PC_mulmod := h.out

abbrev hoP (i : Nat) : Word := SG_PC_ht_open3 + BitVec.ofNat 64 (4 * i)
abbrev hoC (i n : Nat) : List (BitVec 32) := (CODE_ht_open3.drop i).take n

/-! ### Frames -/

theorem ofN {a k : Nat} (h : a + k < 2 ^ 64) : (BitVec.ofNat 64 a + BitVec.ofNat 64 k).toNat = a + k := by
  rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt h]
theorem accN {a k : Nat} (h8 : a % 8 = 0) (hk : k % 8 = 0) (hhi : a + k + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 a + BitVec.ofNat 64 k) 8 = true :=
  acc8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8) hk (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hhi)
theorem accN0 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 a) 8 = true := by
  simpa using accN (k := 0) h8 rfl hhi

/-- The VM window side condition of a safe access. -/
macro "vmb" : tactic => `(tactic| first
  | exact Or.inl (by unfold VM_LO; omega)
  | exact Or.inr (by unfold VM_HI; omega))

theorem accS0 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 2 ^ 24) (hsf : a < VM_LO ∨ VM_HI ≤ a := by vmb) :
    safeAccessValid (BitVec.ofNat 64 a) 8 = true :=
  safeAccessValid_of_align8 h8 (by unfold MEMORY_BYTES; exact hhi) hsf
theorem accS {a k : Nat} (h8 : a % 8 = 0) (hk : k % 8 = 0) (hhi : a + k + 8 ≤ 2 ^ 24) (hsf : a + k < VM_LO ∨ VM_HI ≤ a + k := by vmb) :
    safeAccessValid (BitVec.ofNat 64 a + BitVec.ofNat 64 k) 8 = true := by
  rw [← BitVec.ofNat_add]; exact accS0 (by omega) (by omega) hsf
theorem sav8 {a : Nat} (h8 : a % 8 = 0) (h : a + 8 ≤ 0x1000000) (hsf : a < VM_LO ∨ VM_HI ≤ a := by vmb) :
    safeAccessValid (BitVec.ofNat 64 a) 8 = true :=
  accS0 h8 (by omega) hsf
theorem sacc8 {a : Word} {k : Nat} (h8 : a.toNat % 8 = 0) (hk : k % 8 = 0) (hhi : a.toNat + k + 8 ≤ 2 ^ 24)
    (hsf : a.toNat + k < VM_LO ∨ VM_HI ≤ a.toNat + k := by vmb) : safeAccessValid (a + BitVec.ofNat 64 k) 8 = true := by
  have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine safeAccessValid_of_accessValid (acc8 h8 hk hhi) ?_
  unfold SafeWord; rw [e]; exact hsf

theorem node_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {nd : Node} (hm : MemEqOutside rs s t) (h : NodeAt s (BitVec.ofNat 64 a) nd)
    (ha : a + 24 < 2 ^ 64) (hr : ∀ rng ∈ rs, rng.2 ≤ a ∨ a + 24 ≤ rng.1) : NodeAt t (BitVec.ofNat 64 a) nd := by
  refine NodeAt.of_memEqOutside hm h (fun r h => ?_) (fun r h => ?_) (fun r h => ?_) <;> have := hr r h
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofN (by omega)]; omega
  · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ofN (by omega)]; omega

theorem wdigs_frame {rs : List (Nat × Nat)} {s t : MachineState} {ds : List Nat} {n : Nat} (hm : MemEqOutside rs s t) (h : WDigs s ds n) (hn : n ≤ 22)
    (hr : ∀ rng ∈ rs, rng.2 ≤ 0x1260 ∨ 0x1310 ≤ rng.1) : WDigs t ds n := fun c hc => (hm _ fun r hrm => by
  have := hr r hrm; rw [ofN (a := 0x1260) (by omega)]; omega).trans (h c hc)

theorem coefB_frame {rs : List (Nat × Nat)} {s t : MachineState} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s coefBufB cs)
    (hr : ∀ rng ∈ rs, rng.2 ≤ 0x6000 ∨ 0x6328 ≤ rng.1) : CoefAt t coefBufB cs := by
  have := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, (hm _ fun r hrm => ?_).trans h.last⟩
  · have e : coefBufB + BitVec.ofNat 64 (32 * i) = BitVec.ofNat 64 (0x6000 + 32 * i) := (BitVec.ofNat_add ..).symm
    rw [e]; exact node_frame hm (e ▸ h.mem i hi) (by omega) fun r hrm => by have := hr r hrm; omega
  · have := hr r hrm
    rw [show (800#64 : Word) = BitVec.ofNat 64 800 from rfl, ofN (a := 0x6000) (by omega)]; omega

/-! ### Blocks -/

theorem ret_hsP {i : Nat} (hi : i < 1000) : hsP i &&& ~~~1#64 = hsP i := by
  apply bv_and_not_one_of_even; rw [hsP, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp only [SG_PC_ht_sign, BitVec.toNat_ofNat]; omega

/-- `hs_steps` as cold guest steps: the words run must be cold (checked by `decide`). -/
theorem hs_cold (i n : Nat) {r : Result} (h : symRun {} (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} (hsC i n) (hsP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (hsP i) (hsC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc ho hcs hcold

theorem hs_cold' (i n : Nat) {r : Result} (h : symRun { noAlias := true } (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe { noAlias := true } (hsC i n) (hsP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (hsP i) (hsC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc ho hcs hcold

theorem ho_cold (i n : Nat) {r : Result} (h : symRun {} (hoC i n) (hoP i) 60 = some r) (hin : i + n ≤ CODE_ht_open3.length) (s : MachineState)
    (hpc : s.pc = hoP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} (hoC i n) (hoP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (hoP i) (hoC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound h (CodeAt.sub codeAt_SG_ht_open3 i n hin) s hpc ho hcs hcold

end ShrincsGolfCandidate.S2769.Machine.HtS

namespace ShrincsGolfCandidate.S2769.Machine.Open3

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

variable {α β : Type} {s t : MachineState} {K K' B B' : Nat}

/-- Straight cold steps that end the computation (898's `sdone`). -/
theorem GuestRun.done {v : α} {P : MachineState → α → Prop} {k c : Nat} (hs : ColdSteps s k c t) (hk : k ≤ c) (h : P t v) :
    GuestRun s (pure v) (30 * c) 0 P := by
  simpa using GuestRun.steps hs hk (GuestRun.ret h)

/-- Cold guest `HASH` ECALL. -/
theorem GuestRun.hash {g : MachineState} {q : Query}
    (hf : fetch signImage g = some (.base .ECALL)) (ht0 : g.getReg .x5 = 0#64) (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) (hcold : ColdPC g.pc) (hq : hashInput g = q) :
    GuestRun g (hQuery q) 26 q.blocks (fun u a => u = writeHash g a) :=
  (HybRun.of_hash hf ht0 hv hsafe hcold hq).conseq le_rfl fun _ _ _ ⟨h1, _, h3, h4, _⟩ _ =>
    ⟨h1, by rw [h4]; omega, by omega⟩

theorem GuestRun.map' {p : OracleComp HashSpec α} {P : MachineState → α → Prop} (h : GuestRun s p K B P) (f : α → β) :
    GuestRun s (f <$> p) K B (fun t b => ∃ a, P t a ∧ b = f a) :=
  (HybRun.map h f).conseq le_rfl fun _ _ _ ⟨a, ⟨h1, h2, h3⟩, h4⟩ _ => ⟨⟨a, h1, h4⟩, h2, h3⟩

theorem GuestRun.inv {p : OracleComp HashSpec α} {P : MachineState → α → Prop} {I : α → Prop}
    (h : GuestRun s p K B P) (hi : PathInv I p) : GuestRun s p K B (fun t a => P t a ∧ I a) := fun hh hm =>
  ((h hh hm).inv hi).conseq le_rfl fun _ _ _ ⟨⟨g', hm', hp, h2, h3⟩, hia⟩ _ => ⟨g', hm', ⟨hp, hia⟩, h2, h3⟩

/-- A run followed by a continuation, with the budget split as in 898's `srun (SimRun.bind_flat ..)`. -/
theorem GuestRun.bind' {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {P : MachineState → α → Prop}
    {Q : MachineState → β → Prop} {K'' B'' : Nat}
    (h : GuestRun s p K B P) (h' : ∀ t a, P t a → GuestRun t (f a) K' B' Q) (hK : K + K' ≤ K'') (hB : B + B' ≤ B'') :
    GuestRun s (p >>= f) K'' B'' Q :=
  (GuestRun.bind h h').mono hK hB fun _ _ h => h

end ShrincsGolfCandidate.S2769.Machine.Open3

/-! ### Cold forms of 898's `ActiveLeafSpec`, `HtTreeUSpec` (`HtTreeU`, not ported) and `TreeT.Live` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT.Live

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

theorem bounds {l : Nat} (hl : l < 3) :
    0x620000 ≤ activeBase l ∧ activeBase (l+1) ≤ 0x640000 ∧
    activeBase l + 32 * htL l * htW l = activeBase (l+1) := by
  interval_cases l <;> decide

theorem preserve {s t : MachineState} {l : Nat} {xs : Active} (hl : l < 3)
    (h : ActiveAt s l xs) (m : ∀ a : Word, activeBase l ≤ a.toNat →
    a.toNat < activeBase (l+1) → t.getMem a = s.getMem a) : ActiveAt t l xs := by
  obtain ⟨_, hi, eq⟩ := bounds hl
  refine ⟨h.len, h.size, fun i h1 j h2 => ?_⟩
  have b := Nat.mul_le_mul_right (htW l) h1
  rw [Nat.succ_mul] at b
  rw [Nat.mul_assoc 32] at eq
  obtain ⟨x,y,z⟩ := h.mem i h1 j h2
  refine ⟨(m _ ?_ ?_).trans x, (m _ ?_ ?_).trans y, (m _ ?_ ?_).trans z⟩ <;>
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega

end ShrincsGolfCandidate.S2769.Machine.TreeT.Live

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.Open3 (GuestRun)
open ShrincsGolfCandidate.S2769.Bud

/-- 898's `ActiveLeafSpec` (`HtTreeU`) as cold guest code: LEAF's `guest_ht_leaf_active` statement. -/
def ActiveLeafSpec : Prop := ∀ (s : MachineState) (_ : s.pc = SG_PC_ht_leaf)
    (l tree lf : Nat) (cs : List Nat) (cb : Word) (_ : l < 3) (_ : lf < htN l) (_ : CBuf cb)
    (_ : CoefAt s cb cs) (_ : StackOK s 160) (_ : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (_ : s.getReg .x10 = BitVec.ofNat 64 l) (_ : s.getReg .x11 = BitVec.ofNat 64 tree)
    (_ : s.getReg .x12 = BitVec.ofNat 64 lf) (_ : s.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l)))
    (_ : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (_ : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1)) (_ : s.getReg .x16 = cb),
    GuestRun s (htLeafM l tree lf cs true) (TreeCold.KA l) (htL l * (htW l - 1)) (fun t r =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96*lf, 0x70000 + 96*lf + 96),
        (activeBase l, activeBase (l+1)), stk s 160] ∧
      TreeT.staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ ActiveAt t l r.2)

theorem activeLeaf : ActiveLeafSpec := fun s hp l tree lf cs cb hl hlf hcb hcs hsp hvm h10 h11 h12 h13 h14 h15 h16 =>
  TreeCold.guest_ht_leaf_active TreeCold.Trace.traceD s hp l tree lf cs cb hl hlf hcb hcs hsp hvm h10 h11 h12 h13 h14 h15 h16

/-- Cycles and blocks of the cold `ht_tree` for trees 0..2 (LEAF's `guest_ht_tree_u` with `coldMsU`). -/
def TRK (l : Nat) : Nat := 600 + TreeCold.trCycCold l + 120 + (TreeCold.KmCold l + 390)
def TRB (l : Nat) : Nat := TreeCold.trBlCold l + (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l))

/-- 898's `HtTreeUSpec` as cold guest code: LEAF's `guest_ht_tree_u` statement. -/
def ColdTreeUSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree tr lf cr : Nat) (opn : Nat) (m mu tab : Word), s.pc = SG_PC_ht_tree → l < 3 → tree < 2 ^ 64 →
    tr < 2 ^ 64 → lf < htN (l + 1) → cr < htCarryT (l + 1) → UBAt s l tr lf cr mu → UpAt s l mu →
    MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount l ≤ MEMORY_BYTES → SkSeedInMem s seed →
    opn < htN l → StackMS s 304 → VM_HI + 304 ≤ (s.getReg .x2).toNat →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = ADDR_HT_HEAP → s.getReg .x13 = (-1) →
    s.getReg .x14 = BitVec.ofNat 64 opn → s.getReg .x15 = m → s.getReg .x16 = tab →
    GuestRun s (htTreeU fullUP seed l tree opn tr lf cr) (TRK l) (TRB l) (fun t r =>
      Ret s t callerClob (TreeCold.treeUWCold ((s.getReg .x2).toNat - 112) l) ∧ ActiveAt t l r.active ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_HT_HEAP (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

theorem coldTreeU : ColdTreeUSpec := fun s seed l tree tr lf cr opn m mu tab hpc hl htr hrt hlf hcr hub hup hm hm8 hmlo hmhi
    htab ht8 htlo hthi hseed hop hsp hvm h10 h11 h12 h13 h14 h15 h16 =>
  TreeCold.guest_ht_tree_u TreeCold.Trace.traceD TreeCold.coldMsU s seed l tree tr lf cr opn m mu tab hpc hl htr hrt hlf hcr hub hup
    hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hop hsp hvm h10 h11 h12 h13 h14 h15 h16

end ShrincsGolfCandidate.S2769.Machine.HtS
