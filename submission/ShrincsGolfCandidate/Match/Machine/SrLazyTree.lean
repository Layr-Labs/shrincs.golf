-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SrRead
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.SignerSearch
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.Machine.SrBatchNeed

section E1SrLazyHash

/-! # Tree search, part 3: `ms_hjoin` and `ms_htip` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Img (CallAt)
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)

set_option maxRecDepth 8000

shrincs_block hS := symRun {} ((CODE_ms_hjoin.drop 0).take 1) 0x1000#64 1
shrincs_block hJ := symRun {} ((CODE_ms_hjoin.drop 2).take 9) 0x1000#64 9
shrincs_block hR := symRun {} ((CODE_ms_hjoin.drop 13).take 1) 0x1000#64 1
shrincs_block ht0 := symRun {} (CODE_ms_htip.take 1) 0x1000#64 1
shrincs_block ht1 := symRun {} ((CODE_ms_htip.drop 1).take 7) 0x1000#64 7
shrincs_block ht2 := symRun {} ((CODE_ms_htip.drop 8).take 4) 0x1000#64 4
shrincs_block pad := symRun { noAlias := true } (CODE_KG_tip_pad.take 34) 0x1000#64 34

variable {image : Image} {b : Word} {T : Tab}

theorem adad (b : Word) (i j : Nat) : b + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * j) = ad b (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

theorem ofN {x k : Nat} : BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x + k) := (BitVec.ofNat_add _ _).symm

/-- Registers that the hash routines change. -/
def hCl : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

open ShrincsGolfCandidate.S2795.Machine.Img (ADDR_HBUF ADDR_HOUT)
open Scheme.Fold (wireFoldLeaf)

def padPC (b : Word) := if b = SG_PC_ms_search then SG_PC_tip_pad else KG_PC_tip_pad

theorem jumpPad (hb : SrShared image b) (s : MachineState) (p : s.pc = ad b 408) :
    Steps image s 1 1 (s.setPC (padPC b)) := by
  have h := hb.htip
  rw [← show 396 + 12 = 408 from rfl, ← adAdd] at p
  rcases hb.site with hsite | hsite <;> rw [hsite] at h p ⊢ <;>
    exact Row.hopAt (j := 12) h rfl rfl s p rfl

def leafHdr (l x : Nat) := BitVec.ofNat 64 (256 + l * 4096 + x * 65536)

theorem indexHdr {l x : Nat} (hl : l < 4) (hx : x < 2048) :
    leafHdr l x >>> 16 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  unfold leafHdr
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega), tn (by unfold MEMORY_BYTES; omega)]
  omega

theorem adjust (hb : SrShared image b) (cc : CodeAt image (ad b 396) (CODE_ms_htip.take 12))
    {l x lf i : Nat} (hx : x < 2048) (idx : lf = x + (x - (i - T.tip0))) (s v : MachineState)
    (pre : Steps image s 8 8 v) (pc : v.pc = ad (ad b 396) (if x ≤ i - T.tip0 then 12 else 8))
    (r1 : RegsPreserved hCl s v) (m1 : ∀ a, v.getMem a = s.getMem a)
    (v6 : v.getReg .x6 = leafHdr l x) (v7 : v.getReg .x7 = BitVec.ofNat 64 x)
    (v11 : v.getReg .x11 = BitVec.ofNat 64 (i - T.tip0)) :
    ∃ t, Run image s t 13 ∧ t.pc = padPC b ∧ RegsPreserved hCl s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x6 = leafHdr l lf ∧ t.getReg .x7 = BitVec.ofNat 64 lf := by
  by_cases le : x ≤ i - T.tip0
  · rw [if_pos le, adAdd] at pc
    rw [Nat.sub_eq_zero_of_le le, Nat.add_zero] at idx
    exact ⟨_, ⟨9,9,le_rfl,by decide,pre.trans (jumpPad hb v pc)⟩,rfl,
      fun r hr => r1 r hr, m1, idx.symm ▸ v6, idx.symm ▸ v7⟩
  rw [if_neg le] at pc
  have cc2 : CodeAt image (ad (ad b 396) 8) ((CODE_ms_htip.drop 8).take 4) := CodeAt.sub cc 8 4 (by decide)
  have a2 := symRun_reloc ht2 rfl cc2 v pc trivial
  generalize ez : ht2.res.pc.eval v + _ = w at a2
  let t := ht2.res.st.toState v w
  have p2 : t.pc = ad b 408 := ez.symm.trans ((bv_reloc_off (ad b 396) _ 4112#64 48#64 rfl).trans (adad b 396 12))
  have r2 : RegsPreserved hCl v t := SymState.regsPreserved (st := ht2.res.st) rfl v w
  have m2 := SymState.memEq_of_nil (st := ht2.res.st) rfl v w
  refine ⟨_, ⟨13,13,le_rfl,le_rfl,(pre.trans a2).trans (jumpPad hb t p2)⟩,rfl,
    fun r hr => (r2 r hr).trans (r1 r hr),fun a => (m2 a).trans (m1 a),?_,?_⟩
  · change t.getReg .x6 = _
    simp only [t, SymState.toState_getReg, ht2.res, RegFile.get, E.eval, BinOp.eval, v6, v7, v11,
      bv_ofNat_sub (show i - T.tip0 ≤ x by omega) (by omega)]
    change leafHdr l x + (BitVec.ofNat 64 (x - (i - T.tip0)) <<< 16) = _
    rw [bv_shl_ofNat_eq _ 16 (by decide) (by omega)]
    unfold leafHdr; rw [ofN]; congr 1; omega
  · change t.getReg .x7 = _
    simp only [t, SymState.toState_getReg, ht2.res, RegFile.get, E.eval, BinOp.eval, v7, v11,
      bv_ofNat_sub (show i - T.tip0 ≤ x by omega) (by omega), ofN, idx]

theorem dispatch (hb : SrShared image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 396)
    (hE : Env T s) {i l x lf : Nat} (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0) (hat : AtN T s i)
    (few : T.few = false) (hl : l < 4) (hx : x < 2048)
    (hw : T.w i.log2 6 + (BitVec.ofNat 64 i <<< 16) + 18446744073709551360#64 = leafHdr l x)
    (idx : lf = x + (x - (i - T.tip0))) :
    ∃ t, Run image s t 13 ∧ t.pc = padPC b ∧ RegsPreserved hCl s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x6 = leafHdr l lf ∧ t.getReg .x7 = BitVec.ofNat 64 lf := by
  have cc : CodeAt image (ad b 396) (CODE_ms_htip.take 12) := by
    have H := hb.htip
    split at H <;> have h := CodeAt.sub H 0 12 (by decide) <;> rw [Nat.mul_zero, BitVec.add_zero] at h <;> exact h
  have c0 : CodeAt image (ad b 396) (CODE_ms_htip.take 1) := by
    have h := CodeAt.sub cc 0 1 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at h; exact h
  have a0 := symRun_reloc ht0 rfl c0 s hpc trivial
  have z0 : ht0.res.pc.eval s + (ad b 396 - 4096#64) = ad (ad b 396) 1 := by
    simp only [ht0.res, E.eval, CmpOp.eval, hE.s7, few]
    exact bv_reloc_eq _ 4100#64 _ rfl
  rw [z0] at a0
  let u := ht0.res.st.toState s (ad (ad b 396) 1)
  have hc : CodeAt image (ad (ad b 396) 1) ((CODE_ms_htip.drop 1).take 7) := CodeAt.sub cc 1 7 (by decide)
  have g := hT.tip0
  have nd : T.Nd i := ⟨by omega, hi2⟩
  have e9 : u.getReg .x9 + 48#64 = BitVec.ofNat 64 (T.row i + 8 * 6) := by
    change s.getReg .x9 + _ = _; rw [hat.2]; exact ofN
  have a1 := symRun_reloc ht1 rfl hc u rfl (by
    simp only [Result.obligs, ht1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e9]
    exact rowOk hT nd (k := 6) (by decide))
  have e6 : u.getMem (u.getReg .x9 + 48#64) + (u.getReg .x8 <<< ((16#64).toNat % 64)) + 18446744073709551360#64 = leafHdr l x := by
    rw [e9]; change s.getMem _ + (s.getReg .x8 <<< 16) + _ = _
    rw [hat.1, rowW hT hE nd (by decide)]; exact hw
  have e11 : u.getReg .x8 - u.getReg .x20 = BitVec.ofNat 64 (i - T.tip0) := by
    change s.getReg .x8 - s.getReg .x20 = _
    rw [hat.1, hE.s4, bv_ofNat_sub hi (by omega)]
  generalize eqz : ht1.res.pc.eval u + _ = z at a1
  let v := ht1.res.st.toState u z
  have r1 : RegsPreserved hCl s v := fun r hr => (SymState.regsPreserved (st := ht1.res.st) (clob := hCl) rfl u z r hr).trans (SymState.regsPreserved (st := ht0.res.st) (clob := hCl) rfl s _ r hr)
  have m1 : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil (st := ht1.res.st) rfl u z a).trans (SymState.memEq_of_nil (st := ht0.res.st) rfl s _ a)
  have v6 : v.getReg .x6 = leafHdr l x := e6
  have v7 : v.getReg .x7 = BitVec.ofNat 64 x := by
    change v.getReg .x6 >>> 16 = _; rw [v6, indexHdr hl hx]
  have v11 : v.getReg .x11 = BitVec.ofNat 64 (i - T.tip0) := e11
  have pc : v.pc = ad (ad b 396) (if x ≤ i - T.tip0 then 12 else 8) := by
    change z = _; rw [← eqz]
    dsimp only [ht1.res, E.eval, CmpOp.eval, BinOp.eval]
    refine pcT ?_ rfl rfl
    change (! (v.getReg .x11).ult (v.getReg .x7)) = true ↔ _
    rw [v11, v7, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega
  have pre : Steps image s 8 8 v := a0.trans a1
  exact adjust (T := T) (i := i) hb cc hx idx s v pre pc r1 m1 v6 v7 v11

theorem mask3 (a b c : Node) :
    BitVec.ofNat 64 (nodeHiBit a) ||| (BitVec.ofNat 64 (nodeHiBit b) <<< 1) |||
      (BitVec.ofNat 64 (nodeHiBit c) <<< 2) = BitVec.ofNat 64 (hiMaskOf [a,b,c]) := by
  have e : BitVec.ofNat 64 (nodeHiBit a) = BitVec.ofNat 64 (hiMaskOf [a]) := by
    simp [hiMaskOf]
  have f := hiMaskOf_or_append [a] b (by simp)
  change BitVec.ofNat 64 (hiMaskOf [a]) ||| (BitVec.ofNat 64 (nodeHiBit b) <<< (1 : Nat)) = BitVec.ofNat 64 (hiMaskOf [a,b]) at f
  rw [e,f]
  exact hiMaskOf_or_append [a,b] c (by simp)

theorem header3 {l lf n : Nat} (hl : l < 4) (hf : lf < 1024) (hn : n < 128) (a b c : Node) :
    leafHdr l lf ||| (BitVec.ofNat 64 (hiMaskOf [a,b,c]) <<< 40) ||| (BitVec.ofNat 64 n <<< 33) =
      packHdr0 0 KIND_WOTS_LEAF l lf 0 n (hiMaskOf [a,b,c]) := by
  have e : leafHdr l lf = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 0 := by
    simp [leafHdr,packHdr0,KIND_WOTS_LEAF,Nat.mod_eq_of_lt (show l < 16 by omega),Nat.mod_eq_of_lt (show lf < 4096 by omega)]
  have m := hiMaskOf_lt_pow [a,b,c]
  rw [e, BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 (hiMaskOf [a,b,c]) <<< 40), ← BitVec.or_assoc, packHdr0_or_step _ _ _ _ _ hn,
    packHdr0_or_hiMask _ _ _ _ _ _ (by change _ < 8 at m; omega)]

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyHash

section E1SrLazy

/-!
# Tree search, part 4: the lazy phase is `fillP`

`PutS` (`m1_put` to `m1_look` of the parent) and `PairS` (`m1_pair` to `m1_put`) are the two pieces without control flow. `next_spec` is the induction over the tree.

**Changed 01:08:** in `PutS`, `Same` also keeps the state words 1 to 3 of the child. **Changed 01:06:** `PutS` and `PairS` end with one more part, `Keep T s t`. `LazyTop` (SrTop) needs it: `Env` says nothing about x3 and x4, `Same` nothing about addresses
from `MEMORY_BYTES` on.

**Budget.** `rem` is the number of entries that a subtree can still make, `pot` their own cycles: `cT` for a nonce node, `cJ` for a join, as in `bound.py` (210, 260). Of
these, `cP` (`m1_put`, and the `m1_look` that led to the node) are spent by the parent. A failed way down costs at most `fz`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

namespace Z

/-! ### Budget -/

def rem : Tr → PSt → Nat
  | .tip r, .tip es => r - es.length
  | .join _ n tl tr, .join es l r _ _ => (n - es.length) + rem tl l + rem tr r
  | _, _ => 0
def fz : Tr → Nat
  | .tip _ => 6
  | .join _ _ l r => 27 + max (fz l) (fz r)
/-- `m1_put` with its routines, and the `m1_look` before. -/
abbrev cP : Nat := 130 + 8
abbrev cT : Nat := 210
/-- The signer takes three extra instructions on each HT join. -/
abbrev cJ : Nat → Nat | 0 => 260 | _ + 1 => 263
/-! ### The two pieces -/

/-- An entry in a0, a1, a2. -/
def ERegs (s : MachineState) (e : PEnt) : Prop :=
  s.getReg .x10 = nodeLo0 e.v ∧ s.getReg .x11 = nodeLo1 e.v ∧ nodeHiBit e.v = 0 ∧ s.getReg .x12 = BitVec.ofNat 64 (e.li + 2 ^ 16 * e.ri) ∧ e.li < 2 ^ 16 ∧ e.ri < 2 ^ 16

/-- Same memory except scratch and the addresses in `A`. -/
def Same (T : Tab) (A : Nat → Prop) (s t : MachineState) : Prop := ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ A a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

/-- The registers of the caller apart from those that `ms_search` saves, and all memory outside the search. -/
def Keep (T : Tab) (s t : MachineState) : Prop :=
  RegsPreserved S2795.Machine.Specs.allClob s t ∧ MemEqOutside [(0x1000, 0x1060), (0x110000, srTabHi), (T.F + 112, T.F + 144)] s t

/-- `m1_put` at the child `i` of `p` that half-step `st` of `p` reads, to `m1_look` at `p`. `es`: entries of `i`, all linked; `ds`: entries of the sibling, all linked. -/
def PutSAt (image : Image) (b : Word) (T : Tab) (μ : Nat → Nat) : Prop :=
  ∀ (s : MachineState) (p st n : Nat) (e : PEnt) (es ds : List PEnt), s.pc = ad b 63 → Env T s → 1 ≤ p → p < T.tip0 →
    AtS T s (2 * p + st % 2) es.length → ERegs s e → es.length < T.room (2 * p + st % 2) → es.length = st / 2 → ds.length = (st + 1) / 2 →
    NodeL T s (2 * p + st % 2) es.length es → NodeL T s (2 * p + (st + 1) % 2) ds.length ds →
    s.getMem (BitVec.ofNat 64 (Tab.sa p)) = BitVec.ofNat 64 n → s.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 st →
    ∃ t m k, m ≤ 130 ∧ k ≤ 130 ∧ Steps image s m k t ∧ t.pc = ad b 48 ∧ Env T t ∧ AtS T t p n ∧
      NodeL T t (2 * p + st % 2) (es.length + 1) (es ++ [e]) ∧ t.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 (st + 1) ∧
      WaitAt T t p (st + 1) (if st % 2 = 0 then newP (μ (2 * p)) (es ++ [e]) ds st else newP (μ (2 * p)) ds (es ++ [e]) st) ∧
      Same T (fun a => (Own T (2 * p + st % 2) a ∧ ¬ (Tab.sa (2 * p + st % 2) + 8 ≤ a ∧ a < Tab.sa (2 * p + st % 2) + 32)) ∨ (Tab.sa p + 8 ≤ a ∧ a < Tab.sa p + 32)) s t ∧ Keep T s t

/-- `m1_pair` at node `i` (not the root) with the pair `p` first, to `m1_put`. -/
def PairS (δ : Nat) (image : Image) (b : Word) (T : Tab) (c : Ctx) : Prop :=
  ∀ (s : MachineState) (i st n k x : Nat) (p : Nat × Nat) (q : List (Nat × Nat)) (l r : PSt), s.pc = ad b 56 → Env T s → T.Nd i → i < T.tip0 → AtS T s i n →
    IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
    EntsAt s (T.eb (2 * i)) l.es → EntsAt s (T.eb (2 * i + 1)) r.es → l.es.length ≤ T.room (2 * i) → r.es.length ≤ T.room (2 * i + 1) →
    p.1 < l.es.length → p.2 < r.es.length →
    Amt image s (askP c k x l r p) (101 + δ) fun t e _ m => m = 1 ∧ t.pc = ad b 63 ∧ Env T t ∧ AtS T t i n ∧ ERegs t e ∧ e.li = p.1 ∧ e.ri = p.2 ∧ WaitAt T t i st q ∧
      Same T (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s t ∧ Keep T s t

end Z

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrLazy

section E1SrLazyBlk

/-! # Tree search, part 4: the control blocks `m1_ask`, `m1_look`, `m1_tip` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

shrincs_block l1 := symRun {} ((CODE_ms_search.drop 42).take 4) 0x1000#64 9
shrincs_block l2 := symRun {} ((CODE_ms_search.drop 47).take 1) 0x1000#64 9
shrincs_block l3 := symRun {} ((CODE_ms_search.drop 48).take 2) 0x1000#64 9
shrincs_block l4 := symRun {} ((CODE_ms_search.drop 50).take 6) 0x1000#64 9
shrincs_block l5 := symRun {} ((CODE_ms_search.drop 61).take 1) 0x1000#64 9

variable {image : Image} {b : Word} {T : Tab} {c : Ctx} {s : MachineState}

/-- Steps that change only the registers `cl` (none of `Env`) and no memory. -/
theorem Env.keepZ {t : MachineState} (h : Env T s) (hr : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x24, .x25] s t) (hm : ∀ a, t.getMem a = s.getMem a) : Env T t :=
  ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
    (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun d hd k hk => (hm _).trans (h.tab d hd k hk), fun few i hi j hj => by
      have := h.inp few i hi j hj
      unfold ShrincsGolfCandidate.S2795.Machine.MemPreds.NodeAt at this ⊢
      simpa only [hm] using this⟩

/-- Code shared by both branches of the signer and by keygen before
the pick dispatch. No condition on the flag in register 23. -/
structure LazyCode (image : Image) (b : Word) : Prop extends SrShared image b where
  search : CodeAt image b (CODE_ms_search.take 101)

theorem lazyCode {δ : Nat} (h : WalkAt image b T δ) : LazyCode image b :=
  ⟨h.toSrShared,h.search⟩

/-- `m1_ask`, first part: s8, s9, and the branch at a nonce node. -/
theorem ask_blk (hb : LazyCode image b) (hT : TabOK T) (hpc : s.pc = ad b 42) (hE : Env T s) {i n : Nat} (hi : i < 2 * T.tip0) (hA : AtN T s i)
    (hn : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = ad b (if T.tip0 ≤ i then 61 else 46) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e5 : s.getReg .x22 + s.getReg .x8 <<< ((5#64 : Word).toNat % 64) = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1]
    change _ + BitVec.ofNat 64 i <<< (5 : Nat) = _
    rw [bv_shl_ofNat_eq i 5 (by decide) (by omega), bv_ofNat_add]; unfold Tab.sa; congr 1; omega
  have a := symRun_reloc l1 rfl (CodeAt.sub hb.search 42 4 (by decide)) s hpc (by
    simp only [Result.obligs, l1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, e5, BitVec.add_zero]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega))
  have r := SymState.regsPreserved (st := l1.res.st) (clob := [.x5, .x24, .x25]) rfl s (l1.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l1.res.st) rfl s (l1.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1, (r _ (by decide)).trans hA.2⟩, ?_, ?_⟩, r.mono (by decide), m⟩
  · rw [SymState.toState_pc]
    dsimp only [l1.res, E.eval, CmpOp.eval]
    refine pcT ?_ rfl rfl
    rw [hE.s4, hA.1, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega
  · simp only [SymState.toState_getReg, l1.res, RegFile.get, E.eval, BinOp.eval, e5]
  · simp only [SymState.toState_getReg, l1.res, RegFile.get, E.eval, BinOp.eval, e5, hn]

/-- `m1_ask`, the limit of a join. -/
theorem cap_blk (hb : LazyCode image b) (hT : TabOK T) (hpc : s.pc = ad b 46) (hE : Env T s) {i n : Nat} (hi : T.Nd i) (hi' : i < T.tip0) (hA : AtS T s i n) (hn : n ≤ T.room i) :
    ∃ t, Run image s t 15 ∧ t.pc = ad b (if T.cap i ≤ n then 116 else 48) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e2 : s.getReg .x9 + 16#64 = BitVec.ofNat 64 (T.row i + 8 * 2) := by rw [hA.1.2]; exact bv_ofNat_add _ _
  have g := hT.tip0
  have H := hT.cap i hi
  obtain ⟨u,hu,mu,x6⟩ := Row.loadCall (i := 46) hb.search rfl rfl (Row.capHop hb.toSrShared)
    (by unfold ad; rw [BitVec.add_assoc]; rfl) (Row.cap6 hb.fix) hpc (by rw [e2]; exact rowOk hT hi (k := 2) (by decide))
  rw [hE.s4,hA.1.1,tn (by unfold MEMORY_BYTES; omega),tn (by unfold MEMORY_BYTES; omega),e2,rowW hT hE hi (by decide)] at x6
  change u.getReg .x6 = T.capW i at x6
  rw [H.1] at x6
  have a := symRun_reloc l2 rfl (CodeAt.sub hb.search 47 1 (by decide)) u hu.pc trivial
  generalize eqz : l2.res.pc.eval u + _ = z at a
  have r : RegsPreserved [.x1,.x6] s (l2.res.st.toState u z) :=
    hu.regs.trans (SymState.regsPreserved (st := l2.res.st) (clob := []) rfl u z) (by decide) (by decide)
  have m : ∀ a, (l2.res.st.toState u z).getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil (st := l2.res.st) rfl u z a).trans (mu a)
  refine ⟨_, Row.seq hu.run (m := 1) ⟨1,1,le_rfl,le_rfl,a⟩, ?_, Env.keepZ hE (r.mono (by decide)) m,
    ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc, ← eqz]
  dsimp only [l2.res, E.eval, CmpOp.eval, BinOp.eval]
  refine pcT ?_ rfl rfl
  have : T.room i = 2 * T.cap i := if_pos hi'
  rw [x6, hu.keep .x25, hA.2.2, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega

/-- `m1_look`: does a pair wait? -/
theorem look_blk (hb : LazyCode image b) (hT : TabOK T) (hpc : s.pc = ad b 48) (hE : Env T s) {i n h : Nat} (hi : i < 2 * T.tip0) (hA : AtS T s i n)
    (hw : s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 h) (hh : h < 2 ^ 64) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = ad b (if h = 0 then 50 else 56) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e2 : s.getReg .x24 + 24#64 = BitVec.ofNat 64 (Tab.sa i + 24) := by rw [hA.2.1]; exact bv_ofNat_add _ _
  have a := symRun_reloc l3 rfl (CodeAt.sub hb.search 48 2 (by decide)) s hpc (by
    simp only [Result.obligs, l3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, e2]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega))
  have r := SymState.regsPreserved (st := l3.res.st) (clob := [.x7]) rfl s (l3.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l3.res.st) rfl s (l3.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc]
  dsimp only [l3.res, E.eval, CmpOp.eval, BinOp.eval]
  refine pcF ?_ rfl rfl
  rw [e2, hw, cN, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh]; rfl

/-- `m1_look`, the way down: left and right child in turn. -/
theorem down_blk (hb : LazyCode image b) (hT : TabOK T) (hpc : s.pc = ad b 50) (hE : Env T s) {i n st : Nat} (h1 : 1 ≤ i) (hi : i < T.tip0) (hA : AtS T s i n)
    (hw : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = ad b 42 ∧ Env T t ∧ AtN T t (2 * i + st % 2) ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e2 : s.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := by rw [hA.2.1]; exact bv_ofNat_add _ _
  have a := symRun_reloc l4 rfl (CodeAt.sub hb.search 50 6 (by decide)) s hpc (by
    simp only [Result.obligs, l4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, e2]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega))
  have r := SymState.regsPreserved (st := l4.res.st) (clob := [.x5, .x8, .x9]) rfl s (l4.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l4.res.st) rfl s (l4.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨?_, ?_⟩, r.mono (by decide), m⟩
  · rw [SymState.toState_pc]; exact bv_reloc_off b _ 0xfe0#64 _ rfl
  · simp only [SymState.toState_getReg, l4.res, RegFile.get, E.eval, BinOp.eval, e2, hw, hA.1.1]
    change BitVec.ofNat 64 i <<< (1 : Nat) + (BitVec.ofNat 64 st &&& 1#64) = _
    rw [bv_shl_ofNat_eq i 1 (by decide) (by omega), show BitVec.ofNat 64 st &&& 1#64 = BitVec.ofNat 64 (st % 2) from by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega, bv_ofNat_add]
    congr 1; omega
  · simp only [SymState.toState_getReg, l4.res, RegFile.get, E.eval, BinOp.eval, hA.1.2]
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
    unfold Tab.row
    rw [show (2 * i + st % 2).log2 = i.log2 + 1 from by rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega]
    congr 1

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyBlk

section E1SrLazyTree

/-!
# Tree search, part 4: the induction over the tree

`NextOK`: from `m1_ask` at a node, `nextP` ends at `m1_put` with the new entry in registers, or at `m2_start`. `FillOK`: from `m1_look` at a join, `fillP` ends at `m1_pair`
or at `m2_start`. An entry costs at most `cJ` own cycles; `cP` of them are spent by the parent. A failed way down costs at most `fz`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Pure part -/

/-- Entries that a subtree has, and that it can have in the lazy phase. -/
def have' : PSt → Nat
  | .tip es => es.length
  | .join es l r _ _ => es.length + have' l + have' r
def push (e : PEnt) : PSt → PSt
  | .tip es => .tip (es ++ [e])
  | .join es l r s q => .join (es ++ [e]) l r s q
/-- The indices of a new entry. -/
def EOk (e : PEnt) : PSt → Prop
  | .tip _ => e.li = 0 ∧ e.ri = 0
  | .join _ l r _ _ => e.li < l.es.length ∧ e.ri < r.es.length

theorem push_es (e : PEnt) (st : PSt) : (push e st).es = st.es ++ [e] := by cases st <;> rfl
theorem push_have (e : PEnt) (st : PSt) : have' (push e st) = have' st + 1 := by cases st <;> simp [push, have']; omega

theorem Even.capZ {t : Tr} {st : PSt} (h : Even t st) : st.es.length ≤ t.cap := by cases t <;> cases st <;> first | exact h.elim | exact h | exact h.1
theorem Even.mostZ : ∀ {t : Tr} {st : PSt}, Even t st → have' st ≤ most t
  | .tip _, .tip _, h => h
  | .join .., .join .., h => by
      have h1 := Even.mostZ h.2.2.2.1
      have h2 := Even.mostZ h.2.2.2.2
      have := h.1
      simp only [have', most]; omega
  | .tip _, .join .., h => h.elim
  | .join .., .tip _, h => h.elim

/-- A full list makes no entry. -/
theorem next_full {t : Tr} {k x : Nat} {st : PSt} (h : Even t st) (hf : t.cap ≤ st.es.length) : nextP c t k x st = pure (false, st) := by
  cases t <;> cases st
  · rw [nextP, if_neg (by simpa [Tr.cap, PSt.es] using hf)]
  · exact h.elim
  · exact h.elim
  · rw [nextP, if_neg (by simpa [Tr.cap, PSt.es] using hf)]

/-! ### Memory -/

/-- The memory of the subtree of `i`. -/
def SubO (T : Tab) (i a : Nat) : Prop := ∃ j, Sub i j ∧ j < 2 * T.tip0 ∧ Own T j a

theorem Same.trans {A : Nat → Prop} {s t u : MachineState} (h : Same T A s t) (h' : Same T A t u) : Same T A s u := fun a ha h1 h2 => (h' a ha h1 h2).trans (h a ha h1 h2)
theorem Same.mono {A B : Nat → Prop} {s t : MachineState} (h : Same T A s t) (hA : ∀ a, A a → B a) : Same T B s t := fun a ha h1 h2 => h a ha h1 fun h3 => h2 (hA a h3)
theorem Same.of_eq {A : Nat → Prop} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : Same T A s t := fun _ _ _ _ => h _
theorem Same.own (hT : TabOK T) {A : Nat → Prop} {s t : MachineState} (h : Same T A s t) {j : Nat} (hj : j < 2 * T.tip0) {a : Nat} (ho : Own T j a) (hA : ¬ A a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := h a (own_scrZ hT hj ho).2 (own_scrZ hT hj ho).1 hA

theorem Keep.trans {s t u : MachineState} (h : Keep T s t) (h' : Keep T t u) : Keep T s u :=
  ⟨h.1.trans h'.1 (fun _ h => h) (fun _ h => h), fun a ha => (h'.2 a ha).trans (h.2 a ha)⟩
theorem Keep.of_eq {s t : MachineState} (h : RegsPreserved allClob s t) (h' : ∀ a, t.getMem a = s.getMem a) : Keep T s t := ⟨h, fun a _ => h' a⟩

/-- A node that is not in the subtree of `i` has no address there. -/
theorem SubO.not (hT : TabOK T) {i j a : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j) (hj' : j < 2 * T.tip0) (ho : Own T j a) (h : ¬ Sub i j) : ¬ SubO T i a := fun ⟨k, h1, h2, h3⟩ =>
  h (hT.sep k j a (hi.trans h1.geZ) h2 hj hj' h3 ho ▸ h1)

/-! ### The statements -/

structure Inv (T : Tab) (i : Nat) (s u : MachineState) : Prop where
  env : Env T u
  keep : Keep T s u
  same : Same T (SubO T i) s u

def NextPost (δ : Nat) (b : Word) (T : Tab) (t : Tr) (i : Nat) (st : PSt) (s u : MachineState) (y : Bool × PSt) (κ m : Nat) : Prop :=
  Inv T i s u ∧ Even t y.2 ∧ m + have' st = have' y.2 ∧
  if y.1 = true then κ + cP ≤ cJ δ * m ∧ ∃ st0 e, y.2 = push e st0 ∧ st0.es.length = st.es.length ∧ st.es.length < t.cap ∧ u.pc = ad b 63 ∧ AtS T u i st.es.length ∧ ERegs u e ∧
    EOk e st0 ∧ LazyAt T u t i st.es.length st0
  else κ ≤ cJ δ * m + fz t ∧ u.pc = ad b 116 ∧ y.2.es.length = st.es.length ∧ LazyAt T u t i st.es.length y.2

def NextOK (δ : Nat) (image : Image) (b : Word) (T : Tab) (c : Ctx) (t : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (st : PSt), s.pc = ad b 42 → Env T s → AtN T s i → LazyAt T s t i st.es.length st → Even t st →
    Amt image s (nextP c t k x st) (cJ δ * (most t - have' st) + fz t) (NextPost δ b T t i st s)

def FillPost (δ : Nat) (b : Word) (T : Tab) (β n : Nat) (tl tr : Tr) (i rd : Nat) (es : List PEnt) (h : HalfP) (s u : MachineState) (y : Bool × HalfP) (κ m : Nat) : Prop :=
  Inv T i s u ∧ HalfOK T β n tl tr i rd es y.2 u ∧ m + have' h.l + have' h.r = have' y.2.l + have' y.2.r ∧
  if y.1 = true then κ ≤ cJ δ * m + 2 ∧ u.pc = ad b 56 ∧ y.2.q ≠ [] ∧ AtJ T u i es.length
  else κ ≤ cJ δ * m + 8 + max (fz tl) (fz tr) ∧ u.pc = ad b 116 ∧ y.2.q = []

def FillOK (δ : Nat) (image : Image) (b : Word) (T : Tab) (c : Ctx) (β n : Nat) (tl tr : Tr) (i k x rd : Nat) (es : List PEnt) (fuel : Nat) (h : HalfP) : Prop :=
  ∀ s : MachineState, s.pc = ad b 48 → Env T s → AtJ T s i es.length → HalfOK T β n tl tr i rd es h s →
    Amt image s (fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) fuel h)
      (cJ δ * (most tl + most tr - (have' h.l + have' h.r)) + 8 + max (fz tl) (fz tr)) (FillPost δ b T β n tl tr i rd es h s)

/-- The arithmetic matcher and the physical layout use different units.
The former takes the modulus itself. Changing the matcher leaves all the
entry frames and the position of every pending chain unchanged. -/
abbrev FitsM (T : Tab) (μ : Nat → Nat) := Fits { T with bt := μ }

variable {μ : Nat → Nat}

private def layoutTree (T : Tab) : Tr → Nat → Tr
  | .tip r, _ => .tip r
  | .join _ n l r, i =>
    .join (T.bt (2*i)) n (layoutTree T l (2*i)) (layoutTree T r (2*i+1))

private theorem layoutCap (t : Tr) (i : Nat) : (layoutTree T t i).cap = t.cap := by
  cases t <;> rfl

private theorem layoutFits : ∀ {t : Tr} {i k x : Nat}, FitsM T μ c t i k x →
    Fits T c (layoutTree T t i) i k x
  | .tip _, _, _, _, f => f
  | .join .., _, _, _, f => by
    obtain ⟨a,b,c,_,e,l,r⟩ := f
    exact ⟨a,b,c,rfl,by rw [layoutCap,layoutCap]; exact e,layoutFits l,layoutFits r⟩

private theorem layoutAt {s : MachineState} : ∀ {t : Tr} {i n : Nat} {st : PSt},
    LazyAt T s (layoutTree T t i) i n st ↔ LazyAt T s t i n st
  | .tip _, _, _, st => by cases st <;> rfl
  | .join .., _, _, .tip _ => Iff.rfl
  | .join _ _ l r, _, _, .join .. => by
    simp only [layoutTree, LazyAt, layoutAt (t := l), layoutAt (t := r)]

theorem frameM (hT : TabOK T) {s u : MachineState} {t : Tr} {i rd k x : Nat} {st : PSt}
    (hF : FitsM T μ c t i k x) (hi : 1 ≤ i)
    (keep : ∀ j, Sub i j → j < 2 * T.tip0 → ∀ a, Own T j a →
      u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : LazyAt T s t i rd st) : LazyAt T u t i rd st :=
  layoutAt.mp (LazyAt.frameZ hT (layoutFits hF) hi keep (layoutAt.mpr h))

/-! ### One entry goes to the parent -/

/-- The child after `m1_put`. -/
theorem lazy_push (hT : TabOK T) {u v : MachineState} {t : Tr} {i k x : Nat} {st0 : PSt} {e : PEnt} (hF : FitsM T μ c t i k x) (hi : 2 ≤ i)
    (h : LazyAt T u t i st0.es.length st0) (he : EOk e st0) (hc : st0.es.length < t.cap) (hN : NodeL T v i (st0.es.length + 1) (st0.es ++ [e]))
    (hw : ∀ a, Tab.sa i + 8 ≤ a → a < Tab.sa i + 32 → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a))
    (hm : ∀ j, Sub i j → j ≠ i → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a)) :
    LazyAt T v t i (st0.es.length + 1) (push e st0) := by
  cases t with
  | tip r =>
    cases st0 with
    | join => exact h.elim
    | tip es =>
      refine ⟨hN, by simpa [PSt.es, Tr.cap] using hc, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact h.2.2 y hy
      · rw [List.mem_singleton.mp hy]; exact he
  | join β n tl tr =>
    cases st0 with
    | tip => exact h.elim
    | join es l r st q =>
      obtain ⟨_, h2, h3, h4, h5, h6, h7⟩ := h
      obtain ⟨_, f2, _, _, _, f6, f7⟩ := hF
      have sl : ∀ j, Sub (2 * i) j → Sub i j ∧ j ≠ i := fun j hj => ⟨Sub.upZ (e := 0) (by omega) hj, by have := hj.geZ; omega⟩
      have sr : ∀ j, Sub (2 * i + 1) j → Sub i j ∧ j ≠ i := fun j hj => ⟨Sub.upZ (e := 1) (by omega) hj, by have := hj.geZ; omega⟩
      have n6 := h6.nodeZ (by omega)
      have n7 := h7.nodeZ (by omega)
      refine ⟨fun _ => hN, (hw _ (by omega) (by omega)).trans h2, h3.frameZ h5 hw ?_ ?_, fun y hy => ?_, h5, ?_, ?_⟩
      · exact fun j hj => hm (2 * i) (sl _ (Sub.reflZ _)).1 (by omega) f6.ltZ _ (Or.inr ⟨⟨by omega, f6.ltZ⟩, Or.inl ⟨by omega, by have := n6.room; omega⟩⟩)
      · exact fun j hj => hm (2 * i + 1) (sr _ (Sub.reflZ _)).1 (by omega) f7.ltZ _ (Or.inr ⟨⟨by omega, f7.ltZ⟩, Or.inl ⟨by omega, by have := n7.room; omega⟩⟩)
      · rcases List.mem_append.mp hy with hy | hy
        · exact h4 y hy
        · rw [List.mem_singleton.mp hy]; exact he
      · exact frameM hT f6 (by omega) (fun j hj => hm j (sl j hj).1 (sl j hj).2) h6
      · exact frameM hT f7 (by omega) (fun j hj => hm j (sr j hj).1 (sr j hj).2) h7

theorem cap_room (hT : TabOK T) {t : Tr} {i k x : Nat} (hF : FitsM T μ c t i k x) (hi : 2 ≤ i) : t.cap ≤ T.room i := by
  cases t with
  | tip r => rw [Tab.room, if_neg (by exact Nat.not_lt_of_ge hF.1)]; exact hF.2.2.1.le
  | join β n l r => rw [Tab.room, if_pos hF.2.1]; have : n = T.cap i := (hF.2.2.1 (by omega)).1; simp only [Tr.cap]; omega

/-! ### The loop -/

/-- `NodeL` does not depend on the state words 1 to 3. -/
theorem _root_.ShrincsGolfCandidate.S2769.Machine.Sr.NodeL.frameW (hT : TabOK T) {s t : MachineState} {i rd : Nat} {es : List PEnt} (hi : T.Nd i)
    (hm : ∀ a, Own T i a → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) (h : NodeL T s i rd es) : NodeL T t i rd es := by
  have hr := h.room
  have h0 := hT.tip0.2
  have hi2 := hi.2
  have g1 := hT.eb i hi
  have g2 := hT.lb i hi
  have he : ∀ j < es.length, ∀ z < 24, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩) (by unfold Tab.sa; omega)
  have hl : ∀ j < es.length, lw t (T.eb i) j = lw s (T.eb i) j := fun j hj => by unfold lw; rw [he j hj 16 (by omega)]
  have hf : ∀ f, ∀ j < es.length, fld f t (T.eb i) j = fld f s (T.eb i) j := fun f j hj => by unfold fld; rw [hl j hj]
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩) (by omega)).trans h.cnt, hr, h.le, fun j hj => ?_, fun j hj h' => (hf _ j hj).trans (h.nx j hj h'), fun j hj => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h.ents j hj
    exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by rw [hl j hj]; exact h4, h5⟩
  · rw [hf _ j hj]; exact h.us j hj
  · obtain ⟨h1, h2⟩ := h.bk x hx
    exact ⟨(hm _ (Or.inr ⟨hi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩) (by unfold Tab.sa; omega)).trans h1, Chain.frameZ (fun j hj => he j hj 16 (by omega)) _
      (fun j hj => lt_of_lt_of_le (List.mem_range.mp (List.mem_of_mem_filter hj)) h.le) h2⟩

/-- One turn of `fillP`. -/
theorem fill_step {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (hPut : PutSAt image b T μ) {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt} (hF : FitsM T μ c (.join β n tl tr) i k x)
    (hL : NextOK δ image b T c tl (2 * i) (k - 1) (2 * x)) (hR : NextOK δ image b T c tr (2 * i + 1) (k - 1) (2 * x + 1)) (fuel : Nat) (h : HalfP)
    (hIH : ∀ h' : HalfP, h'.s = h.s + 1 → FillOK δ image b T c β n tl tr i k x rd es fuel h') : FillOK δ image b T c β n tl tr i k x rd es (fuel + 1) h := by
  intro s hpc hE ⟨n', hA, hn'⟩ H
  obtain ⟨z1, z2, ⟨e0', ps, w0, w1, w2, w3⟩, z4, z5, z6, z7⟩ := H.lazy
  obtain ⟨i1, i2, _, f4, _, fl, fr⟩ := hF
  change μ (2 * i) = β at f4
  change i < T.tip0 at i2
  have hll := H.ll
  have hlr := H.lr
  have ml := Even.mostZ H.el
  have mr := Even.mostZ H.er
  have il : 2 * i < 2 * T.tip0 := fl.ltZ
  have ir : 2 * i + 1 < 2 * T.tip0 := fr.ltZ
  have zl : LazyAt T s tl (2 * i) h.l.es.length h.l := by rwa [show min ((h.s + 1) / 2) h.l.es.length = h.l.es.length by omega] at z6
  have zr : LazyAt T s tr (2 * i + 1) h.r.es.length h.r := by rwa [show min (h.s / 2) h.r.es.length = h.r.es.length by omega] at z7
  have rl := (zl.nodeZ (by omega)).room
  have rr := (zr.nodeZ (by omega)).room
  have cl := (hT.cap (2 * i) ⟨by omega, il⟩).2.2
  have cr := (hT.cap (2 * i + 1) ⟨by omega, ir⟩).2.2
  set B := cJ δ * (most tl + most tr - (have' h.l + have' h.r)) with hB
  have hh : hd1 ps < 2 ^ 64 := by
    cases ps with
    | nil => decide
    | cons j ps =>
      have := z5 _ (by rw [w0]; exact List.mem_cons_self)
      simp only [hd1]
      split_ifs at this <;> dsimp only at this <;> omega
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := look_blk (lazyCode hb) hT hpc hE (by omega) hA w2 hh
  cases ps with
  | cons j ps =>
    have hq : h.q ≠ [] := by rw [w0]; simp
    rw [fillP, if_pos (by simpa using hq)]
    refine (Amt.steps (k1 := 2) (K := 0) a1 le_rfl le_rfl (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨⟨E1, Keep.of_eq K1 M1, Same.of_eq M1⟩, ⟨frameM hT (μ := μ) (c := c) (k := k) (x := x) ⟨i1, i2, by assumption, f4, by assumption, fl, fr⟩ i1 (fun _ _ _ _ _ => M1 _) H.lazy, hll, hlr, H.el, H.er⟩, by dsimp only; omega, ?_⟩
    simp only [if_true]
    exact ⟨by omega, by rw [p1, if_neg (by simp [hd1])], hq, n', A1, hn'⟩
  | nil =>
    have hq : h.q = [] := w0
    obtain ⟨t2, a2, p2, E2, A2, K2', M2'⟩ := down_blk (lazyCode hb) hT (by rw [p1]; rfl) E1 i1 i2 A1 ((M1 _).trans z2)
    have M2 : ∀ a, t2.getMem a = s.getMem a := fun a => (M2' a).trans (M1 a)
    have K2 : Keep T s t2 := (Keep.of_eq K1 M1).trans (Keep.of_eq K2' M2')
    rw [fillP, if_neg (by simp [hq])]
    rcases Nat.mod_two_eq_zero_or_one h.s with hs | hs
    · -- left child
      have e0 : h.s % 2 = 0 := by omega
      have e1 : (h.s + 1) % 2 = 1 := by omega
      rw [e0] at A2
      simp only [e0, if_true]
      have F2 : LazyAt T t2 tl (2 * i) h.l.es.length h.l := frameM hT fl (by omega) (fun j _ _ a _ => M2 _) zl
      have G := hL t2 h.l p2 E2 A2 F2 H.el
      refine (Amt.steps (k1 := 8) (K := B + max (fz tl) (fz tr)) (a1.trans a2) (by omega) (by omega) (Amt.bind G (by rcases hb.fee with rfl | rfl <;> (dsimp only [B, cJ]; omega)) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
      rintro u ⟨ok, l'⟩ κ m hκ ⟨I, v1, v2, v3⟩
      dsimp only at v1 v2 v3 ⊢
      have nS : ∀ j, ¬ Sub (2 * i) j → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 a ho =>
        (I.same.own hT h3 ho (SubO.not hT (by omega) h2 h3 ho h1)).trans (M2 _)
      have nI := nS i (fun h => by have := h.geZ; omega) i1 (by omega)
      have nO : ∀ j, Sub (2 * i + 1) j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj =>
        nS j (fun h => Sub.neZ i1 h hj) ((by omega : 1 ≤ 2 * i + 1).trans hj.geZ)
      have Yu : LazyAt T u tr (2 * i + 1) h.r.es.length h.r := frameM hT fr (by omega) nO zr
      have Iu : Inv T i s u := ⟨I.env, K2.trans I.keep, (Same.of_eq M2).trans (I.same.mono fun a ⟨j, h1, h2⟩ => ⟨j, Sub.upZ (e := 0) (by omega) h1, h2⟩)⟩
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at v3 ⊢
        obtain ⟨v3, v4, v5, v6⟩ := v3
        refine Amt.pure ⟨Iu, ⟨⟨fun h1 => (z1 h1).frameZ ⟨by omega, by omega⟩ nI, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2, ?_, fun y hy => ?_, fun y hy => ?_, by rw [show min ((h.s + 1) / 2) l'.es.length = h.l.es.length by omega]; exact v6, by rw [show min (h.s / 2) h.r.es.length = h.r.es.length by omega]; exact Yu⟩, v5.trans H.ll, H.lr, v1, H.er⟩,
          by dsimp only; omega, ?_⟩
        · rw [hq]
          exact ⟨e0', [], rfl, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w1, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w2, trivial⟩
        · have := z4 y hy; dsimp only; rw [v5]; exact this
        · rw [hq] at hy; exact absurd hy List.not_mem_nil
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ] at v3 ⊢; omega), v4, hq⟩
      | true =>
        simp only [if_true] at v3 ⊢
        obtain ⟨v3, st0, e, rfl, v5, v6, v7, v8, v9, v10, v11⟩ := v3
        rw [← v5] at v8 v11 v6
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (z1 h1).cnt, fun _ => rfl⟩
        have P := hPut u i h.s n2 e st0.es h.r.es v7 I.env i1 i2
        rw [e0, e1] at P
        simp only [Nat.add_zero, if_true] at P
        obtain ⟨v, m', k', b1, b2, a3, p3, E3, A3, N3, W3, Q3, S3, K3⟩ := P v8 v9 (lt_of_lt_of_le v6 (cap_room hT fl (by omega))) (by omega) (by omega) (v11.nodeZ (by omega)) (Yu.nodeZ (by omega)) hn2
          ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2)
        have sP : ∀ j, j ≠ i → j ≠ 2 * i → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          S3.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩)))
        have Lv : LazyAt T v tl (2 * i) (st0.es.length + 1) (push e st0) := lazy_push hT fl (by omega) v11 v10 v6 N3 (fun a h1 h2 =>
            S3.own hT (j := 2 * i) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5)
              · exact h5 ⟨h1, h2⟩
              · unfold Tab.sa at h1 h2 h5; omega))
          (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i).trans h1.geZ) h3)
        have Yv : LazyAt T v tr (2 * i + 1) h.r.es.length h.r := frameM hT fr (by omega) (fun j h1 h2 => sP j (by have := h1.geZ; omega) (fun h3 => by
          subst h3; have h4 := h1; exact absurd h4.geZ (by omega)) ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h2) Yu
        have Nv : i ≠ 1 → NodeL T v i rd es := fun h1 => NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs => (S3.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs h5)).trans (nI a ho)) (z1 h1)
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have hp := push_have e st0
        have mst := Even.mostZ v1
        have Iv : Inv T i s v := ⟨E3, Iu.keep.trans K3, Iu.same.trans (S3.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact ⟨2 * i, Sub.upZ (e := 0) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩))⟩
        have J := hIH ⟨push e st0, h.r, h.s + 1, newP β (push e st0).es h.r.es h.s⟩ rfl v p3 E3 ⟨n2, A3, hn2'⟩
          ⟨⟨Nv, W3, by rw [push_es, ← f4]; exact Q3, fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega, fun y hy => (mem_newP hy).2, by rw [show min ((h.s + 1 + 1) / 2) (push e st0).es.length = st0.es.length + 1 by omega]; exact Lv, by rw [show min ((h.s + 1) / 2) h.r.es.length = h.r.es.length by omega]; exact Yv⟩, by dsimp only; omega, by dsimp only; omega, v1, H.er⟩
        refine (Amt.steps a3 b1 b2 (J.mono le_rfl ?_)).mono (by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ, cP, B] at v3 ⊢; omega)) (fun _ _ _ _ _ h => h)
        rintro w ⟨ok, h'⟩ κ' m2 _ ⟨j1, j2, j3, j4⟩
        dsimp only at j2 j3 j4
        refine ⟨⟨j1.env, Iv.keep.trans j1.keep, Iv.same.trans j1.same⟩, j2, by dsimp only; omega, ?_⟩
        cases ok
        · simp only [Bool.false_eq_true, if_false] at j4 ⊢
          exact ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ, cP] at v3 j4 ⊢; omega), j4.2⟩
        · simp only [if_true] at j4 ⊢
          exact ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ, cP] at v3 j4 ⊢; omega), j4.2⟩
    · -- right child
      have e0 : h.s % 2 = 1 := by omega
      have e1 : (h.s + 1) % 2 = 0 := by omega
      rw [e0] at A2
      simp only [e0, one_ne_zero, if_false]
      have F2 : LazyAt T t2 tr (2 * i + 1) h.r.es.length h.r := frameM hT fr (by omega) (fun j _ _ a _ => M2 _) zr
      have G := hR t2 h.r p2 E2 A2 F2 H.er
      refine (Amt.steps (k1 := 8) (K := B + max (fz tl) (fz tr)) (a1.trans a2) (by omega) (by omega) (Amt.bind G (by rcases hb.fee with rfl | rfl <;> (dsimp only [B, cJ]; omega)) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
      rintro u ⟨ok, l'⟩ κ m hκ ⟨I, v1, v2, v3⟩
      dsimp only at v1 v2 v3 ⊢
      have nS : ∀ j, ¬ Sub (2 * i + 1) j → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 a ho =>
        (I.same.own hT h3 ho (SubO.not hT (by omega) h2 h3 ho h1)).trans (M2 _)
      have nI := nS i (fun h => by have := h.geZ; omega) i1 (by omega)
      have nO : ∀ j, Sub (2 * i) j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj =>
        nS j (fun h => Sub.neZ i1 hj h) ((by omega : 1 ≤ 2 * i).trans hj.geZ)
      have Yu : LazyAt T u tl (2 * i) h.l.es.length h.l := frameM hT fl (by omega) nO zl
      have Iu : Inv T i s u := ⟨I.env, K2.trans I.keep, (Same.of_eq M2).trans (I.same.mono fun a ⟨j, h1, h2⟩ => ⟨j, Sub.upZ (e := 1) (by omega) h1, h2⟩)⟩
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at v3 ⊢
        obtain ⟨v3, v4, v5, v6⟩ := v3
        refine Amt.pure ⟨Iu, ⟨⟨fun h1 => (z1 h1).frameZ ⟨by omega, by omega⟩ nI, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2, ?_, fun y hy => ?_, fun y hy => ?_, by rw [show min ((h.s + 1) / 2) h.l.es.length = h.l.es.length by omega]; exact Yu, by rw [show min (h.s / 2) l'.es.length = h.r.es.length by omega]; exact v6⟩, H.ll, v5.trans H.lr, H.el, v1⟩,
          by dsimp only; omega, ?_⟩
        · rw [hq]
          exact ⟨e0', [], rfl, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w1, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w2, trivial⟩
        · have := z4 y hy; dsimp only; rw [v5]; exact this
        · rw [hq] at hy; exact absurd hy List.not_mem_nil
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ] at v3 ⊢; omega), v4, hq⟩
      | true =>
        simp only [if_true] at v3 ⊢
        obtain ⟨v3, st0, e, rfl, v5, v6, v7, v8, v9, v10, v11⟩ := v3
        rw [← v5] at v8 v11 v6
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (z1 h1).cnt, fun _ => rfl⟩
        have P := hPut u i h.s n2 e st0.es h.l.es v7 I.env i1 i2
        rw [e0, e1] at P
        simp only [Nat.add_zero, one_ne_zero, if_false] at P
        obtain ⟨v, m', k', b1, b2, a3, p3, E3, A3, N3, W3, Q3, S3, K3⟩ := P v8 v9 (lt_of_lt_of_le v6 (cap_room hT fr (by omega))) (by omega) (by omega) (v11.nodeZ (by omega)) (Yu.nodeZ (by omega)) hn2
          ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2)
        have sP : ∀ j, j ≠ i → j ≠ 2 * i + 1 → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          S3.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i + 1) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩)))
        have Lv : LazyAt T v tr (2 * i + 1) (st0.es.length + 1) (push e st0) := lazy_push hT fr (by omega) v11 v10 v6 N3 (fun a h1 h2 =>
            S3.own hT (j := 2 * i + 1) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5)
              · exact h5 ⟨h1, h2⟩
              · unfold Tab.sa at h1 h2 h5; omega))
          (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h3)
        have Yv : LazyAt T v tl (2 * i) h.l.es.length h.l := frameM hT fl (by omega) (fun j h1 h2 => sP j (by have := h1.geZ; omega) (fun h3 => by
          subst h3; have h4 := h1; exact Sub.neZ i1 h4 (Sub.reflZ _)) ((by omega : 1 ≤ 2 * i).trans h1.geZ) h2) Yu
        have Nv : i ≠ 1 → NodeL T v i rd es := fun h1 => NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs => (S3.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i + 1) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs h5)).trans (nI a ho)) (z1 h1)
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have hp := push_have e st0
        have mst := Even.mostZ v1
        have Iv : Inv T i s v := ⟨E3, Iu.keep.trans K3, Iu.same.trans (S3.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact ⟨2 * i + 1, Sub.upZ (e := 1) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩))⟩
        have J := hIH ⟨h.l, push e st0, h.s + 1, newP β h.l.es (push e st0).es h.s⟩ rfl v p3 E3 ⟨n2, A3, hn2'⟩
          ⟨⟨Nv, W3, by rw [push_es, ← f4]; exact Q3, fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega, fun y hy => (mem_newP hy).2, by rw [show min ((h.s + 1 + 1) / 2) h.l.es.length = h.l.es.length by omega]; exact Yv, by rw [show min ((h.s + 1) / 2) (push e st0).es.length = st0.es.length + 1 by omega]; exact Lv⟩, by dsimp only; omega, by dsimp only; omega, H.el, v1⟩
        refine (Amt.steps a3 b1 b2 (J.mono le_rfl ?_)).mono (by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ, cP, B] at v3 ⊢; omega)) (fun _ _ _ _ _ h => h)
        rintro w ⟨ok, h'⟩ κ' m2 _ ⟨j1, j2, j3, j4⟩
        dsimp only at j2 j3 j4
        refine ⟨⟨j1.env, Iv.keep.trans j1.keep, Iv.same.trans j1.same⟩, j2, by dsimp only; omega, ?_⟩
        cases ok
        · simp only [Bool.false_eq_true, if_false] at j4 ⊢
          exact ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ, cP] at v3 j4 ⊢; omega), j4.2⟩
        · simp only [if_true] at j4 ⊢
          exact ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ, cP] at v3 j4 ⊢; omega), j4.2⟩

theorem fill_ok {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (hPut : PutSAt image b T μ) {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt} (hF : FitsM T μ c (.join β n tl tr) i k x)
    (hL : NextOK δ image b T c tl (2 * i) (k - 1) (2 * x)) (hR : NextOK δ image b T c tr (2 * i + 1) (k - 1) (2 * x + 1)) :
    ∀ (fuel : Nat) (h : HalfP), tl.cap + tr.cap ≤ fuel + h.s → FillOK δ image b T c β n tl tr i k x rd es fuel h
  | 0, h, hs => by
      intro s hpc hE hA H
      have hcap : tl.cap = tr.cap := hF.2.2.2.2.1
      have h1 := Even.capZ H.el
      have h2 := Even.capZ H.er
      have h3 := H.ll
      have h4 := H.lr
      have e : fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 0 h = fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 1 h := by
        rw [fillP, fillP]
        cases hq : h.q with
        | cons p q => simp
        | nil =>
          rw [if_neg (by simp), if_pos (by omega), next_full H.el (by omega)]
          simp [← hq]
      rw [e]
      refine fill_step hb hT hPut hF hL hR 0 h (fun h' hs' s' _ _ _ H' => ?_) s hpc hE hA H
      have h1 := Even.capZ H'.el
      have h2 := Even.capZ H'.er
      have h3 := H'.ll
      have h4 := H'.lr
      omega
  | fuel + 1, h, hs => fill_step hb hT hPut hF hL hR fuel h fun h' hs' => fill_ok hb hT hPut hF hL hR fuel h' (by omega)

/-! ### A nonce node -/

/-! ### A join, and the induction -/

theorem next_join {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (hPut : PutSAt image b T μ) (hPair : PairS δ image b T c) {β n : Nat} {tl tr : Tr} {i k x : Nat} (hF : FitsM T μ c (.join β n tl tr) i k x) (hi : 2 ≤ i)
    (hL : NextOK δ image b T c tl (2 * i) (k - 1) (2 * x)) (hR : NextOK δ image b T c tr (2 * i + 1) (k - 1) (2 * x + 1)) : NextOK δ image b T c (.join β n tl tr) i k x := by
  intro s st hpc hE hA hZ hV
  cases st with
  | tip => exact hZ.elim
  | join es l r hs q =>
  have hF' := hF
  obtain ⟨_, f2, f3, _, _, fl, fr⟩ := hF
  obtain ⟨f3, f3'⟩ := f3 (by omega)
  change i < T.tip0 at f2
  change n = T.cap i at f3
  obtain ⟨v1, v2, v3, v4, v5⟩ := hV
  have hN := hZ.1 (by omega)
  have ml := Even.mostZ v4
  have mr := Even.mostZ v5
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := ask_blk (lazyCode hb) hT hpc hE (by omega) hA hN.cnt
  rw [if_neg (by omega)] at p1
  obtain ⟨t2, ⟨n2,k2,hn2,hk2,a2⟩, p2, E2, A2, K2, M2⟩ := cap_blk (lazyCode hb) hT p1 E1 ⟨hi, by omega⟩ f2 A1 hN.room
  have I2 : Inv T i s t2 := ⟨E2, (Keep.of_eq K1 M1).trans (Keep.of_eq K2 M2), Same.of_eq fun a => (M2 a).trans (M1 a)⟩
  have Z2 : LazyAt T t2 (.join β n tl tr) i es.length (.join es l r hs q) := frameM hT hF' (by omega) (fun _ _ _ _ _ => (M2 _).trans (M1 _)) hZ
  rw [nextP]
  by_cases hlt : es.length < n
  · rw [if_pos hlt]
    rw [if_neg (by omega)] at p2
    have G := fill_ok hb hT hPut hF' hL hR (rd := es.length) (es := es) (tl.cap + tr.cap) ⟨l, r, hs, q⟩ (by omega) t2 p2 E2 ⟨_, A2, fun _ => rfl⟩ ⟨Z2, v2, v3, v4, v5⟩
    dsimp only at G
    refine (Amt.steps (k1 := 19) (K := cJ δ * (most (.join β n tl tr) - have' (.join es l r hs q)) + 8 + max (fz tl) (fz tr)) (a1.trans a2) (by omega) (by omega)
      (Amt.bind G (by rcases hb.fee with rfl | rfl <;> (simp only [most, have', cJ]; omega)) ?_)).mono (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    rintro u ⟨ok, h⟩ κ m hκ ⟨I, H, u1, u2⟩
    dsimp only at H u1 u2 ⊢
    have Iu : Inv T i s u := ⟨I.env, I2.keep.trans I.keep, I2.same.trans I.same⟩
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, if_false] at u2 ⊢
      refine Amt.pure ⟨Iu, ⟨v1, H.ll, H.lr, H.el, H.er⟩, by simp only [have']; omega, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      exact ⟨by rcases hb.fee with rfl | rfl <;> (simp only [fz, cJ] at u2 ⊢; omega), u2.2.1, rfl, H.lazy⟩
    | true =>
      simp only [if_true] at u2
      obtain ⟨u2, u3, u4, n', u5, u6⟩ := u2
      obtain rfl := u6 (by omega)
      obtain ⟨hl, hr, hs', hq⟩ := h
      cases hq with
      | nil => exact absurd rfl u4
      | cons p q' =>
      dsimp only at H u1 ⊢
      obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := H.lazy
      have n6 := z6.nodeZ (by omega)
      have n7 := z7.nodeZ (by omega)
      have zp := z5 p List.mem_cons_self
      have P := hPair u i hs' es.length k x p q' hl hr u3 I.env ⟨hi, by omega⟩ f2 u5 f3' z2 z3 n6.ents n7.ents n6.room n7.room zp.1 zp.2
      have ml' := Even.mostZ H.el
      have mr' := Even.mostZ H.er
      dsimp only at ml' mr'
      refine Amt.bind P (by rcases hb.fee with rfl | rfl <;> (simp only [most, have', cJ] at u2 ⊢; omega)) ?_
      rintro w e κ' m' hκ' ⟨rfl, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩
      have oth : ∀ j, j ≠ i → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → w.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 a ho =>
        w8.own hT h3 ho fun h4 => h1 (hT.sep j i a h2 h3 (by omega) (by omega) ho (Or.inl ⟨by omega, by omega⟩))
      refine Amt.pure ⟨⟨w2, Iu.keep.trans w9, Iu.same.trans (w8.mono fun a h => ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩,
        ⟨by simpa using hlt, H.ll, H.lr, H.el, H.er⟩, by simp only [have', List.length_append, List.length_singleton]; omega, ?_⟩
      simp only [if_true]
      refine ⟨by rcases hb.fee with rfl | rfl <;> (simp only [cJ, cP] at u2 ⊢; omega), .join es hl hr hs' q', e, rfl, rfl, hlt, w1, w3, w4, ⟨by rw [w5]; exact zp.1, by rw [w6]; exact zp.2⟩, ?_⟩
      refine ⟨fun h1 => NodeL.frameW hT ⟨hi, by omega⟩ (fun a ho h2 => w8.own hT (by omega) ho fun h3 => h2 ⟨by omega, h3.2⟩) (z1 h1), ?_, w7, z4,
        fun y hy => z5 y (List.mem_cons_of_mem _ hy), ?_, ?_⟩
      · exact (w8.own hT (j := i) (by omega) (Or.inl ⟨by omega, by omega⟩) (by omega)).trans z2
      · exact frameM hT fl (by omega) (fun j h1 h2 => oth j (by have := h1.geZ; omega) (by have := h1.geZ; omega) h2) z6
      · exact frameM hT fr (by omega) (fun j h1 h2 => oth j (by have := h1.geZ; omega) (by have := h1.geZ; omega) h2) z7
  · rw [if_neg hlt]
    rw [if_pos (by omega)] at p2
    refine (Amt.steps (k1 := 19) (K := 0) (a1.trans a2) (by omega) (by omega) (Amt.pure ?_)).mono (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    refine ⟨I2, ⟨v1, v2, v3, v4, v5⟩, by simp, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by simp only [fz]; omega, p2, trivial, Z2⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyTree
