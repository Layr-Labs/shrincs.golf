-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-18 by Kasimir. Verify the 448-step clipped row and use paired middle ranks.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified by ty-perbole. Integrate Sikloon-btc PR 994 (9a7f6b94) path routes with the packed verifier startup.
-- Modified 2026-12-17 (Yukon, pad chain): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Use the compact read-only data layout. Identify the packed left descriptor. Specify the packed right-row descriptor.
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.Match.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame
import ShrincsGolfCandidate.Match.Machine.VerifyTopRun
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (CodeAt.sub)

/-- The relocated jumps select the fold schedule and restore both kinds of siblings. -/
def CODE_ht_verify :=
  let h := (((((((((((Machine.CODE_ht_verify).set 71 0x0cc000ef#32).set 93 0x76d0006f#32).set 95 0x57c010ef#32).set 96 0x1a00106f#32).set 153 0xf51ff0ef#32).set 167 0xdecff0ef#32).set 176 0x5a90006f#32).set 205 0xc50ff0ef#32).set 206 0xe7dff0ef#32).set 211 0x3b00006f#32).set 213 0x5590006f#32
  h.take 97 ++ (Machine.CODE_hout_node_c1 ++ Machine.CODE_hout_nodem ++
    Machine.CODE_divmod_144_nhtx) ++ h.drop 147

theorem codeAt_VF_ht_verify : CodeAt verifyImage VF_PC_ht_verify CODE_ht_verify := by
  have link := CodeAt.sub codeAt_routines 561 244 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 561).take 244 = CODE_ht_verify by decide +kernel] at link
  exact link

theorem codeAt_ht_slice (i n : Nat) (h : i + n ≤ 244) :
    CodeAt verifyImage (VF_PC_ht_verify + BitVec.ofNat 64 (4 * i)) ((CODE_ht_verify.drop i).take n) :=
  CodeAt.sub codeAt_VF_ht_verify i n (by exact h)


theorem codeAt_VF_divmod_144_nhtx : CodeAt verifyImage VF_PC_divmod_144_nhtx Machine.CODE_divmod_144_nhtx := by
  have h : (routineWords.drop 683).take 25 = Machine.CODE_divmod_144_nhtx := by decide +kernel
  rw [← h]
  exact CodeAt.sub codeAt_routines 683 25 (by rw [routineWords_length]; decide)

end ShrincsGolfCandidate.S2769.Machine.Survive

/-! The built-image join in PkJoin uses these instruction slices. -/
namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Code -/

def sl (i n : Nat) : List (BitVec 32) := (CODE_ht_verify.drop i).take n
/-- Address of instruction `i`. -/
abbrev pcv (i : Nat) : Word := BitVec.ofNat 64 (0x2044 + 4 * i)

theorem code_sl (i n : Nat) (h : i + n ≤ 244) : CodeAt legacyVerifyImage (pcv i) (sl i n) := by
  have h1 := CodeAt.sub codeAt_VF_ht_verify i n (by have : CODE_ht_verify.length = 244 := by decide +kernel
                                                    omega)
  rwa [show VF_PC_ht_verify = BitVec.ofNat 64 0x2044 from rfl, bv_ofNat_add] at h1

/-- One straight piece of `ht_verify`. -/
theorem stp {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (sl i n) (pcv i) 60 = some r) (h : i + n ≤ 244) (s : MachineState)
    (hpc : s.pc = pcv i) (ho : r.obligs s) : Steps legacyVerifyImage s r.steps r.cycles (r.toState s) := symRun_sound hr (code_sl i n h) s hpc ho


end ShrincsGolfCandidate.S2769.Machine.HtVer

/-! ### The installed verifier -/
namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Code -/

def sl (i n : Nat) : List (BitVec 32) := (CODE_ht_verify.drop i).take n
/-- Address of instruction `i`. -/
abbrev pcv (i : Nat) : Word := BitVec.ofNat 64 (0x19bc + 4 * i)

theorem code_sl (i n : Nat) (h : i + n ≤ 244) : CodeAt verifyImage (pcv i) (sl i n) := by
  have h1 := CodeAt.sub codeAt_VF_ht_verify i n (by have : CODE_ht_verify.length = 244 := by decide +kernel
                                                    omega)
  rwa [show VF_PC_ht_verify = BitVec.ofNat 64 0x19bc from rfl, bv_ofNat_add] at h1

/-- One straight piece of `ht_verify`. -/
theorem stp {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (sl i n) (pcv i) 60 = some r) (h : i + n ≤ 244) (s : MachineState)
    (hpc : s.pc = pcv i) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) := symRun_sound hr (code_sl i n h) s hpc ho

/-! ### Simulation -/

theorem simPre {image : Image} {s t : MachineState} {k cyc m : Nat} {α : Type} {ideal : OracleComp HashSpec α} {P Q : MachineState → α → ExecCost → Prop}
    (hs : Steps image s k cyc t) (hr : SimRun image t ideal m P) (h : ∀ u a c, P u a c → Q u a ((ExecCost.mk k cyc 0 0).add c)) :
    SimRun image s ideal (k + m) Q :=
  (SimRun.steps_then hs hr).conseq le_rfl (by rintro u a c ⟨c', hp, _, rfl⟩ _; exact h u a c' hp)

theorem simPure {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type} {Q : MachineState → α → ExecCost → Prop} (a : α)
    (hs : Steps image s k cyc t) (h : Q t a ⟨k, cyc, 0, 0⟩) : SimRun image s (pure a) k Q :=
  (SimRun.of_steps_val a hs).conseq le_rfl (by rintro u b c ⟨rfl, rfl, rfl⟩ _; exact h)

theorem costMono {c : ExecCost} {K B K' B' : Nat} (h : Cost c K B) (hK : K ≤ K') (hB : B ≤ B') : Cost c K' B' :=
  ⟨h.1.trans (by omega), h.2.trans hB⟩
theorem costAdd {c d : ExecCost} {K B K' B' : Nat} (h : Cost c K B) (h' : Cost d K' B') : Cost (c.add d) (K + K') (B + B') := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  simp only [Cost, ExecCost.add, Nat.mul_add]
  omega
theorem costSteps (k cyc : Nat) : Cost ⟨k, cyc, 0, 0⟩ cyc 0 := ⟨by simp, le_rfl⟩

/-! ### Addresses -/

theorem ofNat_valid {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_align8 h8 hhi

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => by
  have := congrArg BitVec.toNat e
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
  exact h this

/-- A node at a numeric address. -/
def NdA (s : MachineState) (a : Nat) (nd : Node) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = nodeLo0 nd ∧ s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 nd ∧
    s.getMem (BitVec.ofNat 64 (a + 16)) = BitVec.ofNat 64 (nodeHiBit nd)

theorem ndA_iff (s : MachineState) (a : Nat) (nd : Node) : NodeAt s (BitVec.ofNat 64 a) nd ↔ NdA s a nd := by
  unfold NodeAt NdA
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_add]

/-! ### What the whole run needs, and the frame -/

structure Env (s0 : MachineState) (gd : PairedVerify.Item) (p : ParsedSig) (authTop : Nat) : Prop where
  enc : Encodable p
  ro : RodataAt s0
  pool : VerifyTopP.Extra s0
  cut : ∀ l : Fin 4, s0.getMem (BitVec.ofNat 64 (0xfffa70 + 128*l.val + 8*7)) =
    BitVec.ofNat 64 (PairedVerify.row l).cuts
  sig : SigInMem s0 p
  dig : DigMem s0 gd
  slots : SlotsInMem s0 gd.pos p
  top : ∃ pk, TopSlot s0 pk authTop
  topOk : authTop * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX
  sp8 : (s0.getReg .x2).toNat % 8 = 0
  spLo : 0x200000 + 224 ≤ (s0.getReg .x2).toNat
  spHi : (s0.getReg .x2).toNat ≤ Mid.bookBase

abbrev rng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), stk s0 224]
abbrev Fr (s0 s : MachineState) : Prop := MemEqOutside (rng s0) s0 s

/-- Addresses that the whole run leaves alone. -/
def Saf (n : Nat) : Prop := n < 48 ∨ (0x1060 ≤ n ∧ n < 0x1260) ∨ (0x1310 ≤ n ∧ n < 0x1360) ∨ (0x1380 ≤ n ∧ n < 0x1600) ∨ (0x1780 ≤ n ∧ n < 0x3600) ∨
  (0x38d0 ≤ n ∧ n < 0x200000) ∨ (0xff3c90 ≤ n ∧ n < 0x1000000)

/-- Stack pointer inside the routine. -/
def spn (s0 : MachineState) : Nat := (s0.getReg .x2).toNat - 160

variable {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}

theorem Env.spn_spec (E : Env s0 gd p authTop) : spn s0 % 8 = 0 ∧ 0x200040 ≤ spn s0 ∧ spn s0 + 160 ≤ 0xff3c90 ∧ (s0.getReg .x2).toNat = spn s0 + 160 := by
  have h1 := E.sp8; have h2 := E.spLo; have h3 := E.spHi
  unfold spn; simp only [Mid.bookBase] at h3; omega

theorem Env.get (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) (n : Nat) (hn : Saf n) :
    s.getMem (BitVec.ofNat 64 n) = s0.getMem (BitVec.ofNat 64 n) := by
  obtain ⟨h1, h2, h3, h4⟩ := E.spn_spec
  apply h
  intro r hr
  have hlt : n < 2 ^ 64 := by unfold Saf at hn; omega
  rw [bv_ofNat_toNat_of_lt hlt]
  unfold Saf at hn
  simp only [rng, stk, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [h4] <;> omega

theorem Env.node (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) (n : Nat) (nd : Node) (hn : NodeAt s0 (BitVec.ofNat 64 n) nd)
    (h0 : Saf n) (h1 : Saf (n + 8)) (h2 : Saf (n + 16)) : NdA s n nd := by
  obtain ⟨a, b, c⟩ := (ndA_iff _ _ _).1 hn
  exact ⟨(E.get h _ h0).trans a, (E.get h _ h1).trans b, (E.get h _ h2).trans c⟩

theorem Env.rodata (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) :
    RodataAt s := by
  apply VerifyTopP.ro_keep E.ro
  rintro a ⟨r, hr, ha, _⟩
  rw [List.mem_singleton.mp hr] at ha
  have sp := E.spHi
  apply h
  intro w hw
  simp only [rng, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [stk, RO_FOLD_ODD, Mid.bookBase] at ha sp ⊢ <;> omega

theorem Env.extra (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) :
    VerifyTopP.Extra s := by
  apply VerifyTopP.extra_keep E.pool
  rintro a ⟨r, hr, ha, _⟩
  rw [List.mem_singleton.mp hr] at ha
  have sp := E.spHi
  apply h
  intro w hw
  simp only [rng, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [stk, Mid.bookBase] at ha sp ⊢ <;> omega

/-- Row as installed by the variable-width decoder. -/
def metaRow (l : Nat) : List Nat :=
  [htHeight l, htN l, htBitOffset l, htL l, htW l, htV l, htCarryT l, (PairedVerify.row l).cuts,
   K_HIT_144 * htCarryT l, N_HTX l % 2^64, N_HTX l / 2^64, htBarrettM l,
   packedLeft (Fin.ofNat 4 l), htDeep l, slotA (1 + htChainOff l),
   packedRight (Fin.ofNat 4 l)]

private def descriptor := (dataSections.getD 18 (0, [])).2

private theorem descriptor_word (l : Fin 4) (i : Fin 16) :
    bytesToWordLE ((descriptor.drop (8 * (16 * l.val + i.val))).take 8) =
      BitVec.ofNat 64 ((metaRow l.val).getD i.val 0) := by
  fin_cases l <;> fin_cases i <;> decide +kernel

/-- Each layer rereads the same immutable descriptor. -/
theorem Env.row (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) {l : Nat} (hl : l < 4) (i : Nat) (hi : i < 16) :
    s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l + 8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := by
  have link : (RO_META, descriptor) ∈ dataSections := List.mem_of_getElem? (i := 18) rfl
  have m := (E.rodata h).section link (16*l+i) (by rw [show descriptor.length = 1424 by rfl]; omega)
  rw [show 0xfffa70 + 128*l + 8*i = RO_META + 8*(16*l+i) by unfold RO_META RODATA_LO; omega]
  exact m.trans (descriptor_word ⟨l,hl⟩ ⟨i,hi⟩)


theorem loadedCut {s : MachineState} (h : RodataAt s) (l : Fin 4) :
    s.getMem (BitVec.ofNat 64 (0xfffa70 + 128*l.val + 8*7)) =
      BitVec.ofNat 64 (PairedVerify.row l).cuts := by
  have link : (RO_META, descriptor) ∈ dataSections := List.mem_of_getElem? (i := 18) rfl
  have m := h.section link (16*l.val+7) (by rw [show descriptor.length = 1424 by rfl]; have := l.isLt; omega)
  rw [show 0xfffa70 + 128*l.val + 8*7 = RO_META + 8*(16*l.val+7) by unfold RO_META RODATA_LO; omega]
  exact m.trans (descriptor_word l ⟨7,by decide⟩)

/-- Memory changes inside one run. -/
theorem Fr.step {s t : MachineState} {rs : List (Nat × Nat)} (h : Fr s0 s) (hm : MemEqOutside rs s t) (hs : ∀ r ∈ rs, ∃ q ∈ rng s0, q.1 ≤ r.1 ∧ r.2 ≤ q.2) :
    Fr s0 t := fun a ha => (hm a fun r hr => by
      obtain ⟨q, hq, h1, h2⟩ := hs r hr
      have := ha q hq; omega).trans (h a ha)

/-! ### Registers that a layer keeps -/

structure LR (s0 : MachineState) (l tree lf : Nat) (t : MachineState) : Prop where
  x2 : t.getReg .x2 = BitVec.ofNat 64 (spn s0)
  x8 : t.getReg .x8 = BitVec.ofNat 64 l
  x9 : t.getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l)
  x18 : t.getReg .x18 = BitVec.ofNat 64 tree
  x19 : t.getReg .x19 = BitVec.ofNat 64 lf

theorem LR.keep {l tree lf : Nat} {s t : MachineState} {c : List Reg} (h : LR s0 l tree lf s) (hr : RegsPreserved c s t)
    (hc : ([.x2, .x8, .x9, .x18, .x19] : List Reg).all (fun r => !c.contains r) = true) : LR s0 l tree lf t := by
  have k : ∀ r ∈ ([.x2, .x8, .x9, .x18, .x19] : List Reg), t.getReg r = s.getReg r := fun r hm => hr r fun hcc => by
    have := List.all_eq_true.mp hc r hm
    simp at this; exact this hcc
  exact ⟨(k _ (by decide)).trans h.x2, (k _ (by decide)).trans h.x8, (k _ (by decide)).trans h.x9, (k _ (by decide)).trans h.x18,
    (k _ (by decide)).trans h.x19⟩

theorem nrKeep {a b d : Reg} {nd : Node} {s t : MachineState} {c : List Reg} (h : NodeRegs s a b d nd) (hr : RegsPreserved c s t)
    (hc : ([a, b, d] : List Reg).all (fun r => !c.contains r) = true) : NodeRegs t a b d nd := by
  have k : ∀ r ∈ ([a, b, d] : List Reg), t.getReg r = s.getReg r := fun r hm => hr r fun hcc => by
    have := List.all_eq_true.mp hc r hm
    simp at this; exact this hcc
  exact ⟨(k _ (by simp)).trans h.1, (k _ (by simp)).trans h.2.1, (k _ (by simp)).trans h.2.2⟩

/-- Address of a field of the metadata row, as the code computes it. -/
theorem row_add (l i : Nat) : BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffa70 + 128 * l + i) := bv_ofNat_add _ _

theorem and_one (n : Nat) : BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  have h := bv_and_mask_eq (BitVec.ofNat 64 n) 1 (by decide)
  rw [show BitVec.ofNat 64 (2 ^ 1 - 1) = 1#64 from rfl] at h
  rw [h, BitVec.toNat_ofNat]
  congr 1
  omega

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}

/-! ### Hash calls -/

theorem ecall_fetch (i : Nat) (_hi : i < 244) (hw : CODE_ht_verify[i]? = some 0x00000073#32) (s : MachineState) (hpc : s.pc = pcv i) :
    fetch verifyImage s = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_VF_ht_verify i 0x00000073#32 hw s (by rw [hpc, show VF_PC_ht_verify = BitVec.ofNat 64 0x19bc from rfl, bv_ofNat_add]), decode_ecall]

/-- A hash call of `ht_verify` with its answer at `ADDR_HOUT`. -/
theorem hash_step {s : MachineState} (i src b : Nat) (q : Query) (hi : i < 244) (hw : CODE_ht_verify[i]? = some 0x00000073#32) (hpc : s.pc = pcv i)
    (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * b)) (h12 : s.getReg .x12 = ADDR_HOUT)
    (hb : 1 ≤ b) (h8 : src % 8 = 0) (hr : src + 64 * b ≤ 0x1000000) (hq : hashInput s = q) (hqb : q.blocks = b) :
    SimRun verifyImage s (hQuery q) 1 (fun t a c => t.pc = pcv (i + 1) ∧ HoutAt t a ∧ (∀ r, t.getReg r = s.getReg r) ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧
      Cost c 0 b) := by
  have hv := hashArgumentsValid_of s (BitVec.ofNat 64 src) ADDR_HOUT b h10 h11 h12 hb (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hr) (by decide) (by decide)
  refine (SimRun.of_hash (ecall_fetch i hi hw s hpc) h5 hv hq).conseq le_rfl ?_
  rintro t a c ⟨rfl, rfl⟩ _
  have hw4 := writeHash_getMem_words s a
  rw [h12] at hw4
  refine ⟨?_, fun j hj => ?_, fun r => writeHash_getReg _ _ _, fun x hx => ?_, ?_⟩
  · rw [writeHash_pc, hpc]
    exact (bv_ofNat_add _ 4).trans (congrArg _ (by omega))
  · interval_cases j
    · simpa using hw4.1
    · exact hw4.2.1
    · exact hw4.2.2.1
    · exact hw4.2.2.2
  · have h0 := hx (0x1000, 0x1060) (by simp)
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert h0 <;> decide
  · simp only [Cost, hqb, le_refl, and_true, Nat.add_zero]

theorem htL_le : ∀ l < 4, htL l ≤ 22 ∧ 1 ≤ htL l ∧ htW l ≤ 54 ∧ 1 ≤ htW l ∧ 1 + htChainOff l + htL l ≤ 133 ∧ htN l ≤ 992 ∧ htV l ≤ 443 := by decide

/-- The leaf node, or nothing if the word is rejected. -/
def leafO (l tree lf n : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec (Option Node) := if PairedVerify.FoldOK l ds then some <$> PairedVerify.foldLeafM l tree lf n ds x else pure none

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
