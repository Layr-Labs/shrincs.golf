import Mathlib.Data.List.GetD
import ShrincsGolfCandidate.Match.Machine.SignChain
import ShrincsGolfCandidate.Match.Machine.FtsOwnerSpec
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.FtsTools

/-! # `bgs_build_owner`: code blocks, calls, chain lemmas, owner context (split out of `FtsOwner1.lean` by FTS-N so that
the row pass (`SgMerge`) does not depend on the owner proofs). -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.SgVm

set_option maxRecDepth 8000


variable {s t : MachineState}

/-! ### Code blocks -/

/-- Address of instruction `i`. -/
abbrev pcO (i : Nat) : BitVec 64 := 0x2780#64 + BitVec.ofNat 64 (4 * i)

macro "bbo_block " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun { noAlias := true } ((NAT_CODE_bbo.drop $i).take $k) (pcO $i) 40)

theorem blk {cfg : Config} {f i k : Nat} {r : Result} (hr : symRun cfg ((NAT_CODE_bbo.drop i).take k) (pcO i) f = some r) (hk : i + k ≤ 183)
    (hpc : s.pc = pcO i) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub codeAt_NAT_bbo i k hk) s hpc ho

/-- Owner helpers packed between the jumps in the search routine. -/
macro "searchHelper " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun { noAlias := true } ((NAT_CODE_ms_search.drop $i).take $k) (NAT_PC_ms_search + BitVec.ofNat 64 (4 * $i)) 40)

/-- A block of one of the helper fragments that unit A moved out of the search words (`F1860`, `F186c`, `F18a4`). -/
theorem fragStep {cfg : Config} {f : Nat} {code : List (BitVec 32)} {b : Word} {r : Result}
    (hr : symRun cfg code b f = some r) (hc : CodeAt emuSignImage b code) (hpc : s.pc = b) (ho : r.obligs s) :
    Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr hc s hpc ho

theorem searchStep {cfg : Config} {f i k : Nat} {r : Result}
    (hr : symRun cfg ((NAT_CODE_ms_search.drop i).take k) (NAT_PC_ms_search + BitVec.ofNat 64 (4 * i)) f = some r)
    (hk : i + k ≤ 361) (hpc : s.pc = NAT_PC_ms_search + BitVec.ofNat 64 (4 * i)) (ho : r.obligs s) :
    Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub codeAt_NAT_ms_search i k hk) s hpc ho

/-- `n` nodes, 32 bytes apart. -/
def Arr (s : MachineState) (A n : Nat) (g : Nat → Node) : Prop := ∀ j < n, Nd s (A + 32 * j) (g j)

theorem getD_push {α : Type} (as : List α) (a d : α) (j : Nat) : (as ++ [a]).getD j d = if j < as.length then as.getD j d else if j = as.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · simp [h2]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- The array grows by one node. -/
theorem Arr.push {α : Type} {A i : Nat} {as : List α} {a d : α} {f : α → Node} {rs : List (Nat × Nat)} (h : Arr s A i fun j => f (as.getD j d)) (hl : as.length = i)
    (hA : A + 32 * i + 24 ≤ 2 ^ 64) (hn : Nd t (A + 32 * i) (f a)) (hm : MemEqOutside rs s t) (hr : ∀ r ∈ rs, A + 32 * i ≤ r.1 ∨ r.2 ≤ A) :
    Arr t A (i + 1) fun j => f ((as ++ [a]).getD j d) := by
  intro j hj
  simp only [getD_push]
  rcases (show j < i ∨ j = i by omega) with hji | rfl
  · rw [if_pos (by omega)]
    exact (h j hji).frame hm (by omega) fun r h' => by have := hr r h'; omega
  · rw [if_neg (by omega), if_pos hl.symm]; exact hn

theorem Arr.frame {A n : Nat} {g : Nat → Node} {rs : List (Nat × Nat)} (h : Arr s A n g) (hm : MemEqOutside rs s t) (hA : A + 32 * n ≤ 2 ^ 64)
    (hr : ∀ r ∈ rs, A + 32 * n ≤ r.1 ∨ r.2 ≤ A) : Arr t A n g :=
  fun j hj => (h j hj).frame hm (by omega) fun r h' => by have := hr r h'; omega

/-! ### Calls -/

abbrev hbR : Nat × Nat := (0x1000, 0x1060)

theorem chainCall (hpc : s.pc = NAT_PC_run_chain) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) (pos r ow d j st n : Nat) (nd : Node)
    (hb : st + n < 128) (h : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r j d 0 0)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow)) (h15 : s.getReg .x15 = BitVec.ofNat 64 st) (h16 : s.getReg .x16 = BitVec.ofNat 64 n)
    (h17 : s.getReg .x17 = if r = 14 ∧ d = 2 then 1#64 else 0#64) :
    Run s (ftsChainM pos r ow d j st n nd) (28 + 23 * n) n fun t x => t.pc = R ∧ NodeRegs t .x10 .x11 .x12 x ∧ Fr callerClob [hbR] s t := by
  rw [← chainIdeal_eq_ftsChainM]
  refine (SharedSign.runChain_spec codeAt_NAT_run_chain codeAt_NAT_worker s hpc KIND_BGS_GUARD r j d (bgsWord1 pos 0 ow) st n _ nd hb h.1 h.2.1 h.2.2 h13 h14 h15 h16
    (by rw [h17]; simp)).conseq (by omega) ?_
  rintro t x c ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ _
  exact ⟨⟨h1.trans hR, ⟨h2, h3, h4⟩, h5.mono (by decide), h6⟩, by rw [h9]; nlinarith, h9.le⟩

theorem chainResume (hpc : s.pc = NAT_PC_run_chain) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) (pos r ow d j st n : Nat) (nd : Node)
    (hb : st + n < 128) (h : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r j d st 0)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow)) (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = BitVec.ofNat 64 n)
    (h17 : s.getReg .x17 = 0#64) (hord : ¬(r = 14 ∧ d = 2)) :
    Run s (ftsChainM pos r ow d j st n nd) (28 + 23 * n) n fun t x => t.pc = R ∧ NodeRegs t .x10 .x11 .x12 x ∧ (st = 0 → t.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r j d n 0) ∧ t.getReg .x15 = 0#64 ∧ Fr callerClob [hbR] s t := by
  rw [← chainIdeal_eq_ftsChainM, show decide (r = 14 ∧ d = 2) = false by simp [hord]]
  refine (SharedSign.runChainHeader codeAt_NAT_run_chain codeAt_NAT_worker s hpc KIND_BGS_GUARD r j d (bgsWord1 pos 0 ow) st n false nd
    0 (by decide) (by simp) hb h.1 h.2.1 h.2.2 (by rw [h13, h15]; simp) (by intro e; subst st; exact h13) h14 h15 h16 h17).toSimRun.conseq (by omega) ?_
  rintro t x c ⟨h1, h2, h3, h4, ha, h5, h6, h7, h8, h9, _⟩ _
  exact ⟨⟨h1.trans hR, ⟨h2, h3, h4⟩, ha, (h5 .x15 (by decide)).trans h15, h5.mono (by decide), h6⟩, by rw [h9]; nlinarith, h9.le⟩

theorem mergeCall (hpc : s.pc = NAT_PC_hash_merge_m) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) (kind r w j d : Nat) (a b : Node)
    (h10 : s.getReg .x10 = packHdr0 0 kind r j d 0 0) (h11 : s.getReg .x11 = BitVec.ofNat 64 w)
    (ha : NodeRegs s .x12 .x13 .x14 a) (hb : NodeRegs s .x15 .x16 .x17 b) :
    Run s (hQuery (wireCircuit 1 le_rfl kind r w j d 0 [a, b])) 20 1 fun t x => t.pc = R ∧ HoutAt t x ∧ t.getReg .x12 = ADDR_HOUT ∧ Fr callerClob [hbR] s t := by
  refine (hashMergePacket codeAt_NAT_hash_merge_m s hpc kind r w j d 0 a b h10 h11 ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2).conseq le_rfl ?_
  rintro t x c ⟨h1, h2, h3, h4, h5, h6, h7, _, _, _, xp, _, rfl⟩ _
  refine ⟨⟨h1.trans hR, fun i hi => ?_, xp, h6.mono (by decide), h7⟩, by simp only; omega, le_rfl⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  exacts [h2, h3, h4, h5]

theorem c1Call (hpc : s.pc = NAT_PC_hout_node_c1) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) {x : BitVec 256} (h7 : s.getReg .x7 = 7#64) (hp : s.getReg .x12 = ADDR_HOUT)
    (h : HoutAt s x) : ∃ t, Steps emuSignImage s 12 15 t ∧ t.pc = R ∧ NodeRegs t .x10 .x11 .x12 (chainNodeOf x) ∧ Fr callerClob [] s t := by
  obtain ⟨t, h0, h1, h2, h3, h4, h5, h6⟩ := SignOut.houtCore_chain_spec codeAt_NAT_hout_nodem s hpc hp h7 x (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))
  exact ⟨t, h0, h1.trans hR, ⟨h2, h3, h4⟩, h5.mono (by decide), fun a _ => h6 a⟩

/-! ### Header words -/

theorem hdr {k r j d : Nat} (hk : k < 16) (hr : r < 16) (hj : j < 4096) (hd : d < 32) :
    ((BitVec.ofNat 64 (k * 256) ||| BitVec.ofNat 64 r <<< 12) ||| BitVec.ofNat 64 j <<< 16) ||| BitVec.ofNat 64 d <<< 28 = packHdr0 0 k r j d 0 0 := by
  have h := packHdr0_or_fields 0 k r j d 0 (by decide) hk hr hj hd (by decide)
  rw [shl_nat k 8] at h
  simpa using h

theorem hdr0 {k r j : Nat} (hk : k < 16) (hr : r < 16) (hj : j < 4096) :
    (BitVec.ofNat 64 (k * 256) ||| BitVec.ofNat 64 r <<< 12) ||| BitVec.ofNat 64 j <<< 16 = packHdr0 0 k r j 0 0 0 := by
  simpa using hdr hk hr hj (show 0 < 32 by decide)

/-! ### Chains in two parts -/

theorem chain_add (pos r ow d j : Nat) : ∀ a st b nd, ftsChainM pos r ow d j st (a + b) nd =
    ftsChainM pos r ow d j st a nd >>= ftsChainM pos r ow d j (st + a) b
  | 0, st, b, nd => by simp [ftsChainM]
  | a + 1, st, b, nd => by
    rw [show a + 1 + b = a + b + 1 by omega]
    simp only [ftsChainM, bind_assoc]
    refine bind_congr fun x => ?_
    rw [chain_add pos r ow d j a (st + 1) b, show st + 1 + a = st + (a + 1) by omega]

/-- A chain that runs in one go. -/
theorem chain_full {pos r ow d j e : Nat} {nd : Node} {K B : Nat} {P : MachineState → Node → Prop} (he : e ≤ cap r d)
    (h : Run s (ftsChainM pos r ow d j 0 (cap r d) nd) K B P) : Run s (ftsChainSaveM pos r ow d j e nd) K B fun t b => P t b.1 := by
  have e1 := chain_add pos r ow d j (cap r d - e) 0 e nd
  rw [Nat.sub_add_cancel he, Nat.zero_add] at e1
  rw [e1] at h
  exact run_ghost h

/-! ### What stays fixed -/

/-- One call: round, owner, position, free stack bytes, output address, opened leaf and digits, and whether the owner is the opened one. -/
structure Own where
  (r ow pos F dst lf : Nat) (act : Bool) (ds : List Nat)

structure Own.Ok (o : Own) : Prop where
  r : o.r < 15
  F8 : o.F % 8 = 0
  F0 : 0x200000 ≤ o.F
  F1 : o.F + 144 ≤ 0xfffa70
  d8 : o.dst % 8 = 0
  d0 : 0xa0000 ≤ o.dst
  d1 : o.dst + 64 * ownerPairs o.r ≤ 0xd0000
  lf : o.lf < 2 ^ roundL o.r
  ds : ∀ d, o.ds.getD d 0 ≤ cap o.r d

/-- Row of the round table. -/
def rowW (r : Nat) : BitVec 64 := roWords.getD (89 + r) 0

theorem row_facts : ∀ r < 15, (∀ d < roundL r, (extractByte (rowW r) d).zeroExtend 64 = BitVec.ofNat 64 (cap r d)) ∧
    (r ≠ 14 → (extractByte (rowW r) 4).zeroExtend 64 = BitVec.ofNat 64 (roundL r)) ∧
    (extractByte (rowW r) 7).zeroExtend 64 = BitVec.ofNat 64 (1 + ftsEdgeOff r) := by decide +kernel

theorem shape : ∀ r < 15, roundL r ≤ 4 ∧ 2 ≤ roundL r ∧ (r = 14 → roundL r = 2) ∧ 1 + ftsEdgeOff r + roundL r ≤ 47 ∧ ∀ d < 4, cap r d ≤ 14 ∨ r = 14 ∧ d = 2 := by
  decide +kernel

structure Ctx (o : Own) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 o.F
  x8 : s.getReg .x8 = BitVec.ofNat 64 o.r
  x19 : s.getReg .x19 = if o.act then BitVec.ofNat 64 o.lf else -1
  x20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow)
  x21 : s.getReg .x21 = BitVec.ofNat 64 (roundL o.r)
  out : s.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst
  rowP : s.getMem (BitVec.ofNat 64 (o.F + 112)) = BitVec.ofNat 64 (0xfffd38 + 8 * o.r)
  row : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r
  dig : ∀ d < (caps o.r).length, s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0)

/-- Registers that the climb changes. -/
def cClob : List Reg := callerClob ++ [.x22, .x23, .x24, .x25, .x26, .x27]
/-- Everything that the climb may write. -/
def cWr (o : Own) : List (Nat × Nat) := [(0x1000, 0x1060), (0x2000, 0x2600), (0x4500, 0x4540), (0x5c200, 0x5c600), (0xa0000, 0xb0000), (o.F + 120, o.F + 144)]

theorem Ctx.frame {o : Own} (ok : o.Ok) (h : Ctx o s) {cl : List Reg} {rs : List (Nat × Nat)} (hf : Fr cl rs s t) (hc : ∀ r ∈ cl, r ∈ cClob) (hr : Sub rs (cWr o)) : Ctx o t := by
  have hf := hf.weaken hc hr
  have h1 := ok.r; have h2 := ok.F0; have h3 := ok.F1
  have hc4 : (caps o.r).length ≤ 4 := by unfold caps; split_ifs <;> decide
  have key : ∀ a, a + 8 ≤ 0x1000000 → (0x1060 ≤ a ∧ a < 0x2000 ∨ 0x200000 ≤ a ∧ (a < o.F + 120 ∨ o.F + 144 ≤ a)) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat hf.2 (by omega) fun r hr => by
    simp only [cWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  exact ⟨(hf.1 _ (by decide)).trans h.x2, (hf.1 _ (by decide)).trans h.x8, (hf.1 _ (by decide)).trans h.x19, (hf.1 _ (by decide)).trans h.x20,
    (hf.1 _ (by decide)).trans h.x21, (key _ (by omega) (by omega)).trans h.out, (key _ (by omega) (by omega)).trans h.rowP,
    (key _ (by omega) (by omega)).trans h.row, fun d hd => (key _ (by omega) (by omega)).trans (h.dig d hd)⟩

/-- Node whose chain is opened at level `d`. -/
def Own.sib (o : Own) (d : Nat) : Nat := o.lf / 2 ^ (roundL o.r - 1 - d) ^^^ 1
def Own.slot (o : Own) (d : Nat) : Nat := slotA (1 + ftsEdgeOff o.r + d)

theorem Own.Ok.slot_le {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : o.slot d % 8 = 0 ∧ 0x2000 ≤ o.slot d ∧ o.slot d + 32 ≤ 0x2600 := by
  have := (shape o.r ok.r).2.2.2.1
  unfold Own.slot slotA; omega

theorem Own.Ok.sib_lt {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : o.sib d < 2 ^ (d + 1) := by
  refine Nat.xor_lt_two_pow ?_ (Nat.one_lt_two_pow (by omega))
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show d + 1 + (roundL o.r - 1 - d) = roundL o.r by omega]
  exact ok.lf

theorem Own.Ok.cap_le {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : cap o.r d ≤ 14 ∧ ¬ (o.r = 14 ∧ d = 2) := by
  have h := shape o.r ok.r
  have h1 : ¬ (o.r = 14 ∧ d = 2) := by rintro ⟨h1, rfl⟩; have := h.2.2.1 h1; omega
  exact ⟨(h.2.2.2.2 d (by omega)).resolve_right h1, h1⟩

end ShrincsGolfCandidate.S2769.Machine.FtsOwn
