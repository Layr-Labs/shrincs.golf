import ShrincsGolfCandidate.F139_2846.Machine.VerifyTopFinish
import ShrincsGolfCandidate.F139_2846.Machine.VerifyHtCost
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtDigest
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCarry
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtClimb
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankCall
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankLoop
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtMain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Simplex (Kq step_pos)
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTopTrial (KeyAt)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTopWords (lo hi)

set_option maxRecDepth 16000

private abbrev stack := VerifyStart.stack
private abbrev posSlot : Word := stack + 16#64
private abbrev payloadSlot : Word := stack + 8#64
private abbrev savedSlot : Word := stack + 264#64

structure Shared (s : MachineState) (pk : PublicKey) (pos payload : Nat) (sig : Sig) : Prop where
  stackReg : s.getReg .x2 = stack
  saved : s.getMem savedSlot = 0x1008#64
  key : KeyAt s pk
  data : RodataAt verifyImage s
  slots : WireSlots.At s (sigParts sig)
  counterBounds : CtrInBounds sig
  position : s.getMem posSlot = lo pos
  payloadWord : s.getMem payloadSlot = lo payload

/-- State at the head of the main function's hypertree loop. -/
structure LayerEntry (s : MachineState) (pk : PublicKey) (pos payload : Nat) (sig : Sig)
    (layer : Fin 4) (child : BitVec 256) : Prop extends Shared s pk pos payload sig where
  pc : s.pc = 0x10f4#64
  index : s.getReg .x9 = lo layer.val
  answerPtr : s.getReg .x18 = 0x1180#64
  mask : s.getReg .x27 = 0xffffffff#64
  answerSlot : s.getMem (stack + 24#64) = 0x1180#64
  headerSlot : s.getMem (stack + 32#64) = lo (0x1020 + 256 * layer.val)
  child0 : s.getReg .x10 = child.extractLsb' 0 64
  child1 : s.getReg .x11 = child.extractLsb' 64 64
  child2 : s.getReg .x13 = child.extractLsb' 128 64
  child3 : s.getReg .x15 = child.extractLsb' 192 64

structure TopEntry (s : MachineState) (pk : PublicKey) (pos payload : Nat) (sig : Sig)
    (cur : NodeM) : Prop extends Shared s pk pos payload sig where
  pc : s.pc = 0x13f0#64
  root0 : s.getReg .x22 = (packNodeM cur).1
  root1 : s.getReg .x23 = (packNodeM cur).2

structure RejectEntry (s : MachineState) : Prop where
  pc : s.pc = 0x1418#64
  stackReg : s.getReg .x2 = stack
  saved : s.getMem savedSlot = 0x1008#64
  code : s.getReg .x22 = 1#64

private def entryState : SymState :=
  let regs := RegFile.init.set .x2 (.c stack)
  let regs := regs.set .x8 (.c 0x1000#64)
  { SymState.init with regs := regs.set .x18 (.c 0x1180#64) }

shrincs_block entryBlock := symRunAux {} verify_block_10cc 0x10cc#64 11 entryState

private theorem entry_eq (s : MachineState) (hpc : s.pc = 0x10cc#64) (hsp : s.getReg .x2 = stack)
    (h8 : s.getReg .x8 = 0x1000#64) (h18 : s.getReg .x18 = 0x1180#64) :
    entryState.toState s 0x10cc#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm | exact h8.symm | exact h18.symm

/-- Transfer the BGS answer and position into the first hypertree iteration. -/
theorem enter (s : MachineState) (pk : PublicKey) (pos payload : Nat) (sig : Sig) (child : BitVec 256)
    (hpc : s.pc = 0x10cc#64) (hsp : s.getReg .x2 = stack)
    (h8 : s.getReg .x8 = 0x1000#64) (h18 : s.getReg .x18 = 0x1180#64)
    (h27 : s.getReg .x27 = 0xffffffff#64) (hchild : AnswerAt s child)
    (hsaved : s.getMem savedSlot = 0x1008#64) (hkey : KeyAt s pk)
    (hdata : RodataAt verifyImage s) (hslots : WireSlots.At s (sigParts sig))
    (hctr : CtrInBounds sig)
    (hpos : s.getMem (stack + 72#64) = lo pos) (hpayload : s.getMem payloadSlot = lo payload) :
    ∃ t, Steps verifyImage s 10 10 t ∧ LayerEntry t pk pos payload sig 0 child := by
  let t := entryBlock.res.toState s
  have ho : ∀ o ∈ entryBlock.res.st.obl, o.holds s := by simp [entryBlock.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_10cc 0x10cc#64 11 entryState
    entryBlock.res entryBlock codeAt_verify_block_10cc ho).1
  rw [entry_eq s hpc hsp h8 h18] at hs
  have hf : MemEqOutside [(posSlot.toNat, (stack + 40#64).toNat)] s t := by
    apply SymState.memEqOutside s
    intro kv hk w hw
    have hr := hw (posSlot.toNat, (stack + 40#64).toNat) (by simp)
    simp only [entryBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> intro he <;> rw [he] at hr <;>
      simp only [Addr.eval] at hr <;> exact (by decide : ¬ _) hr
  have hbyte : ∀ i, i < verifyImage.data.length →
      t.getByte (BitVec.ofNat 64 (dataBase verifyImage + i)) =
        s.getByte (BitVec.ofNat 64 (dataBase verifyImage + i)) := by
    intro i hi
    have hlen : verifyImage.data.length = 135271 := by simpa only [verifyImage] using verifyRodataBytes_length
    rw [hlen] at hi
    apply hf.getByte
    · intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      decide
    · intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      right
      have haddr : (stack + 40#64).toNat = 0xfdeea8 := rfl
      rw [haddr, dataBase_verify, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  have htData : RodataAt verifyImage t := by
    intro i hi
    exact (hbyte i hi).trans (hdata i hi)
  have htSlots := hslots.of_frame hf (by intro r hr; simp only [List.mem_singleton] at hr; subst r; decide)
  have htKey : KeyAt t pk := ⟨(hf _ (by intro r hr; simp only [List.mem_singleton] at hr; subst r; decide)).trans hkey.1,
    (hf _ (by intro r hr; simp only [List.mem_singleton] at hr; subst r; decide)).trans hkey.2⟩
  exact ⟨t, hs, ⟨⟨rfl, hsaved, htKey, htData, htSlots, hctr, hpos, hpayload⟩,
    rfl, rfl, rfl, h27, rfl, rfl, hchild.1, hchild.2.1, hchild.2.2.1, hchild.2.2.2⟩⟩

private theorem reject (s : MachineState) (h : RejectEntry s) :
    SimRun verifyImage s (pure false) 17 (VerifyAfterTail.Halts 17) := by
  obtain ⟨t, hs, hf, h0, h10⟩ := VerifyFinish.finish s h.pc h.stackReg h.saved
  refine (SimRun.of_steps_val false hs).conseq le_rfl ?_
  rintro t' b c ⟨rfl, rfl, rfl⟩ _
  exact ⟨hf, h0, h10.trans h.code, le_rfl⟩

private theorem top (s : MachineState) (pk : PublicKey) (pos payload : Nat) (sig : Sig) (cur : NodeM)
    (hpos : pos < BGS_POS) (hpayload : payload < BGS_T_MSG) (h : TopEntry s pk pos payload sig cur) :
    SimRun verifyImage s (VerifyTopIdeal.verify pk pos payload sig.topQuot cur) 2211
      (VerifyAfterTail.Halts 2211) := by
  obtain ⟨h0, h1⟩ := h.slots.quotients (4 : Fin 5)
  have hlo : (BitVec.ofNat 128 sig.topQuot.val).extractLsb' 0 64 = lo sig.topQuot.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero, lo]
    omega
  have hhi : (BitVec.ofNat 128 sig.topQuot.val).extractLsb' 64 64 = hi sig.topQuot.val := by
    have hcap : qTopCap < 2 ^ 128 := by decide
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hi]
    rw [Nat.mod_eq_of_lt (sig.topQuot.isLt.trans hcap)]
  have he0 : s.getMem 0x2f60#64 = lo sig.topQuot.val := h0.trans hlo
  have he1 : s.getMem 0x2f68#64 = hi sig.topQuot.val := h1.trans hhi
  exact (VerifyTopFinish.run s pk cur pos payload sig.topQuot h.pc h.stackReg hpos hpayload h.key
    h.saved h.position he0 he1 h.payloadWord h.root0 h.root1).conseq (by decide) (fun _ _ _ h _ => h)

/-- Bound each layer by its fixed chain work and a separate allowance for
    unranking, control flow, compression and the authentication path. -/
def layerBudget (l : Fin 4) : Nat := 173 * htVerifyChains l + 26000

def htTopBudget : Nat :=
  10 + (layerBudget 0 + (layerBudget 1 + (layerBudget 2 + (layerBudget 3 + 2211))))

theorem htTopBudget_succ_le : htTopBudget + 1 ≤ 407000 := by decide

theorem htTopBudget_le : htTopBudget ≤ 407000 :=
  (Nat.le_succ _).trans htTopBudget_succ_le

def IterationPost {α : Type} (P : MachineState → α → Prop) (k : Nat)
    (t : MachineState) (a : Option α) (c : ExecCost) : Prop :=
  c.cycles ≤ k ∧ match a with
    | none => RejectEntry t
    | some a => P t a

def NonTopRun (pk : PublicKey) (pos payload : Nat) (sig : Sig) (l next : Fin 4) (hl : l ≠ 3) : Prop :=
  ∀ s child, LayerEntry s pk pos payload sig l child →
    SimRun verifyImage s (VerifyHtIdeal.layer pos l child (sig.ht l) hl) (layerBudget l)
      (IterationPost (fun t => LayerEntry t pk pos payload sig next) (layerBudget l))

def LastRun (pk : PublicKey) (pos payload : Nat) (sig : Sig) : Prop :=
  ∀ s child, LayerEntry s pk pos payload sig 3 child →
    SimRun verifyImage s (VerifyHtIdeal.verifyPrefix pos 3 child (sig.ht 3)) (layerBudget 3)
      (IterationPost (fun t => TopEntry t pk pos payload sig) (layerBudget 3))

private theorem counter_lt (sig : Sig) (l : Fin 4) (h : CtrInBounds sig) :
    (sig.ht l).ctr < 2 ^ 24 := by
  have hq : (sig.ht l).ctr / Simplex.step l ≤ Kq := by
    unfold CtrInBounds at h
    fin_cases l
    · change (sig.ht 0).ctr / Simplex.step 0 ≤ Kq
      simp only [Simplex.step] at h ⊢
      omega
    · change (sig.ht 1).ctr / Simplex.step 1 ≤ Kq
      simp only [Simplex.step] at h ⊢
      omega
    · change (sig.ht 2).ctr / Simplex.step 2 ≤ Kq
      simp only [Simplex.step] at h ⊢
      omega
    · change (sig.ht 3).ctr / Simplex.step 3 ≤ Kq
      simp only [Simplex.step] at h ⊢
      omega
  have hb : (Kq + 1) * Simplex.step l ≤ 2 ^ 24 := by fin_cases l <;> decide
  exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (step_pos l)).mp (by omega)) hb

private theorem Shared.of_mem {s t : MachineState} {pk pos payload sig}
    (h : Shared s pk pos payload sig) (hsp : t.getReg .x2 = stack) (hm : t.mem = s.mem) :
    Shared t pk pos payload sig := by
  have he (a : Word) : t.getMem a = s.getMem a := by simp only [MachineState.getMem, hm]
  exact ⟨hsp, (he _).trans h.saved, ⟨(he _).trans h.key.1, (he _).trans h.key.2⟩,
    fun i hi => by simp only [RodataAt, MachineState.getByte, he]; exact h.data i hi,
    h.slots.of_mem (fun a _ _ => he a), h.counterBounds, (he _).trans h.position,
    (he _).trans h.payloadWord⟩

private theorem Shared.of_frame {s t : MachineState} {pk pos payload sig} {ranges : List (Nat × Nat)}
    (h : Shared s pk pos payload sig) (hsp : t.getReg .x2 = stack) (hf : MemEqOutside ranges s t)
    (hal : ∀ r ∈ ranges, r.1 % 8 = 0 ∧ r.2 % 8 = 0)
    (hd : ∀ r ∈ ranges, (0x1000 ≤ r.1 ∧ r.2 ≤ 0x2000) ∨
      (0x2f80 ≤ r.1 ∧ r.2 ≤ stack.toNat) ∨
      (stack.toNat + 24 ≤ r.1 ∧ r.2 ≤ stack.toNat + 72)) :
    Shared t pk pos payload sig := by
  have hd' (r : Nat × Nat) (hr : r ∈ ranges) := hd r hr
  have hstack : stack.toNat = 0xfdee80 := rfl
  simp only [hstack] at hd'
  have hg (a : Word) (ha : a.toNat < 0x1000 ∨
      (0xfdee80 ≤ a.toNat ∧ a.toNat < 0xfdee98) ∨ 0xfdeec8 ≤ a.toNat) :
      ∀ r ∈ ranges, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
    intro r hr
    have := hd' r hr
    omega
  have hdata : RodataAt verifyImage t := by
    intro i hi
    have hlen : verifyImage.data.length = 135271 := by simpa only [verifyImage] using verifyRodataBytes_length
    have hi' : i < 135271 := hlen ▸ hi
    have ha : 0xfdeec8 ≤ (lo (dataBase verifyImage + i)).toNat := by
      rw [dataBase_verify, bv_ofNat_toNat_of_lt (by omega)]
      omega
    exact (hf.getByte hal _ (hg _ (Or.inr (Or.inr ha)))).trans (h.data i hi)
  exact ⟨hsp, (hf _ (hg _ (by decide))).trans h.saved,
    ⟨(hf _ (hg _ (by decide))).trans h.key.1, (hf _ (hg _ (by decide))).trans h.key.2⟩,
    hdata, h.slots.of_frame hf (by intro r hr; have := hd' r hr; omega), h.counterBounds,
    (hf _ (hg _ (by decide))).trans h.position, (hf _ (hg _ (by decide))).trans h.payloadWord⟩

structure UnrankEntry (s : MachineState) (pk : PublicKey) (pos payload : Nat) (sig : Sig)
    (l : Fin 4) (r : Fin (layerCount l)) (auth0 : NodeM) : Prop extends Shared s pk pos payload sig where
  pc : s.pc = verify_pc_unrank_wots
  link : s.getReg .x1 = 0x1290#64
  layer : s.getReg .x10 = lo l.val
  rank : VerifyAccRankWords.pair s .x11 .x12 = BitVec.ofNat 128 r.val
  digits : s.getReg .x13 = VerifyAccRankCall.digitsPtr
  authLo : s.getMem VerifyAccHtCarry.carrySlot = (packNodeM auth0).1
  authHi : s.getReg .x8 = (packNodeM auth0).2
  index : s.getReg .x9 = lo l.val
  answerPtr : s.getReg .x18 = 0x1180#64
  cut : s.getReg .x19 = lo (htH l - if l = 3 then 1 else 0)
  leaf : s.getReg .x20 = lo (htLeafIdx pos l)
  tree : s.getReg .x21 = htTreeAddr pos l
  mask : s.getReg .x27 = 0xffffffff#64
  answerSlot : s.getMem (stack + 24#64) = 0x1180#64
  headerSlot : s.getMem (stack + 32#64) = lo (0x1020 + 256 * l.val)

def digestRank (l : Fin 4) (ls : HtLayerSig l) (a : BitVec 256) : Option (Fin (layerCount l) × NodeM) :=
  if wotsValidAns l a then (carrySplice l ls.authQuot (wotsPayload l a)).map (fun n => (wotsRank l a, n))
  else none

private theorem quotient_words (s : MachineState) (sig : Sig) (l : Fin 4)
    (h : WireSlots.At s (sigParts sig)) :
    s.getMem (VerifyAccHtCarry.qAddress l) = lo (sig.ht l).authQuot.val ∧
      s.getMem (VerifyAccHtCarry.qAddress l + 8#64) = hi (sig.ht l).authQuot.val := by
  let i : Fin 5 := ⟨l.val, by have := l.isLt; omega⟩
  have hi₀ : i.val < 4 := l.isLt
  have hq : WireSlots.quotient (sigParts sig) i = BitVec.ofNat 128 (sig.ht l).authQuot.val := by
    simp [WireSlots.quotient, hi₀, i, sigParts, l.isLt]
  have ha : WireSlots.quotientAddr i = VerifyAccHtCarry.qAddress l := by
    rw [WireSlots.quotientAddr, ← show lo 0x2f20 = 0x2f20#64 from rfl, bv_ofNat_add]
  obtain ⟨h₀, h₁⟩ := h.quotients i
  rw [ha, hq] at h₀ h₁
  have hcap : qAuthCap l < 2 ^ 128 := by fin_cases l <;> decide
  have hlt : (sig.ht l).authQuot.val < 2 ^ 128 := (sig.ht l).authQuot.isLt.trans hcap
  constructor
  · rw [h₀]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero, lo]
    rw [Nat.mod_eq_of_lt hlt]
  · rw [h₁]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hi]
    rw [Nat.mod_eq_of_lt hlt]

/-- Execute the two rejection gates and the rank reduction after the digest. -/
private theorem rank_after_digest (s : MachineState) (pk : PublicKey) (pos payload : Nat)
    (sig : Sig) (l : Fin 4) (a : BitVec 256)
    (h : Shared s pk pos payload sig) (hpc : s.pc = 0x11a8#64)
    (ha : AnswerAt s a) (h9 : s.getReg .x9 = lo l.val)
    (h13 : s.getReg .x13 = lo (16 * l.val)) (h14 : s.getReg .x14 = lo (htH l))
    (h16 : s.getReg .x16 = lo (8 * l.val)) (h18 : s.getReg .x18 = 0x1180#64)
    (h20 : s.getReg .x20 = lo (htLeafIdx pos l)) (h21 : s.getReg .x21 = htTreeAddr pos l)
    (h27 : s.getReg .x27 = 0xffffffff#64)
    (hbuf : s.getMem (stack + 24#64) = 0x1180#64)
    (hhead : s.getMem (stack + 32#64) = lo (0x1020 + 256 * l.val)) :
    SimRun verifyImage s (pure (digestRank l (sig.ht l) a)) 335
      (IterationPost (fun t (x : Fin (layerCount l) × NodeM) =>
        UnrankEntry t pk pos payload sig l x.1 x.2) 347) := by
  obtain ⟨k, hk, t, ht, htp, hcode, htm, htr, hnum, hp⟩ :=
    VerifyAccRankGate.run s l a hpc h13 h16 h18 ha h.data
  have htShared := h.of_mem ((htr .x2 (by decide)).trans h.stackReg) htm
  by_cases hv : wotsValidAns l a = true
  · have hcarryPc : t.pc = 0x11f4#64 := htp.trans (if_pos hv)
    obtain ⟨hq0, hq1⟩ := quotient_words t sig l htShared.slots
    obtain ⟨u, htu, hup, huNode, huSp, hur, huf⟩ :=
      VerifyAccHtCarry.run t l (sig.ht l).authQuot a hcarryPc htShared.stackReg
        ((htr .x13 (by decide)).trans h13) ((htr .x16 (by decide)).trans h16)
        (hp hv) hq0 hq1 htShared.data
    have huShared := htShared.of_frame huSp huf
      (by intro r hr; simp only [VerifyAccHtCarry.ranges, List.mem_singleton] at hr; subst r; decide)
      (by intro r hr; simp only [VerifyAccHtCarry.ranges, List.mem_singleton] at hr; subst r; decide)
    have hPres (r : Reg) (h₀ : r ∉ VerifyAccRankGate.clobbers)
        (h₁ : r ∉ VerifyAccHtCarry.regs) : u.getReg r = s.getReg r :=
      (hur r h₁).trans (htr r h₀)
    cases hc : carrySplice l (sig.ht l).authQuot (wotsPayload l a) with
    | none =>
      have hr : RejectEntry u :=
        ⟨by simpa only [hc, Option.isSome_none, Bool.false_eq_true, if_false] using hup,
          huSp, huShared.saved, (hur .x22 (by decide)).trans hcode⟩
      rw [digestRank, if_pos hv, hc, Option.map_none]
      refine (SimRun.of_steps_val none (ht.trans htu)).conseq (by omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨by dsimp [ExecCost]; omega, hr⟩
    | some node =>
      obtain ⟨hLo, hHi⟩ := huNode node hc
      have hvRank : lo128 a < htKr l * layerCount l :=
        by
          simp only [wotsValidAns, Bool.and_eq_true, decide_eq_true_eq] at hv
          exact hv.1
      have huPair : VerifyAccRankStep.dividend u = BitVec.ofNat 128 (lo128 a) := by
        unfold VerifyAccRankStep.dividend VerifyAccRankWords.pair at *
        rw [hur .x10 (by decide), hur .x11 (by decide)]
        exact hnum
      obtain ⟨m, hm, v, huv, hpc', hlink, hl, hrank, hd, hcut, hvm, hvr⟩ :=
        VerifyAccRankCall.run u l a (by simpa only [hc, Option.isSome_some, if_true] using hup)
          huSp ((hPres .x9 (by decide) (by decide)).trans h9)
          ((hPres .x13 (by decide) (by decide)).trans h13)
          ((hPres .x14 (by decide) (by decide)).trans h14) huShared.data huPair hvRank
      have hReg (r : Reg) (h₀ : r ∉ VerifyAccRankGate.clobbers)
          (h₁ : r ∉ VerifyAccHtCarry.regs) (h₂ : r ∉ VerifyAccRankCall.clobbers) :
          v.getReg r = s.getReg r := (hvr r h₂).trans (hPres r h₀ h₁)
      have hMem (w : Word) (hw : ∀ r ∈ VerifyAccHtCarry.ranges, w.toNat < r.1 ∨ r.2 ≤ w.toNat) :
          v.getMem w = s.getMem w := by
        rw [MachineState.getMem, hvm]
        exact (huf w hw).trans (by rw [MachineState.getMem, htm]; rfl)
      have hframe := huShared.of_mem ((hvr .x2 (by decide)).trans huSp) hvm
      have he : UnrankEntry v pk pos payload sig l (wotsRank l a) node :=
        ⟨hframe, hpc', hlink, hl, hrank, hd, by rwa [MachineState.getMem, hvm],
          (hvr .x8 (by decide)).trans hHi, (hReg .x9 (by decide) (by decide) (by decide)).trans h9,
          (hReg .x18 (by decide) (by decide) (by decide)).trans h18, hcut,
          (hReg .x20 (by decide) (by decide) (by decide)).trans h20,
          (hReg .x21 (by decide) (by decide) (by decide)).trans h21,
          (hReg .x27 (by decide) (by decide) (by decide)).trans h27,
          (hMem _ (by decide)).trans hbuf, (hMem _ (by decide)).trans hhead⟩
      rw [digestRank, if_pos hv, hc, Option.map_some]
      refine (SimRun.of_steps_val (some (wotsRank l a, node)) ((ht.trans htu).trans huv)).conseq (by omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨by dsimp [ExecCost]; omega, he⟩
  · have hr : RejectEntry t :=
      ⟨by rwa [if_neg hv] at htp, htShared.stackReg, htShared.saved, hcode⟩
    rw [digestRank, if_neg hv]
    refine (SimRun.of_steps_val none ht).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
    exact ⟨by dsimp [ExecCost]; omega, hr⟩

/-- The layer's first hash either rejects or establishes the entry to unranking. -/
theorem digest_to_unrank (s : MachineState) (pk : PublicKey) (pos payload : Nat)
    (sig : Sig) (l : Fin 4) (child : BitVec 256)
    (hp : pos < BGS_POS) (h : LayerEntry s pk pos payload sig l child) :
    SimRun verifyImage s (do
      let a ← qQuery (reqWotsDigest l.val (htLeafIdx pos l) (sig.ht l).ctr (htTreeAddr pos l) child)
      return digestRank l (sig.ht l) a) 380
      (IterationPost (fun t (x : Fin (layerCount l) × NodeM) =>
        UnrankEntry t pk pos payload sig l x.1 x.2) 521) := by
  obtain ⟨u, hsu, hup, hu5, hu6, hu12, hu14, hu16, hu20, hu21, hum, hur⟩ :=
    VerifyAccHtDigest.prepare s l pos (sig.ht l).ctr h.pc h.stackReg h.index h.answerPtr h.mask hp
      h.position (h.slots.counters l) (counter_lt sig l h.counterBounds) h.data
  have hr := VerifyAccHtDigest.query u l (htLeafIdx pos l) (sig.ht l).ctr (htTreeAddr pos l) child
    hup hu5 ((hur .x9 (by decide)).trans h.index) hu12 ((hur .x18 (by decide)).trans h.answerPtr)
    hu6 hu21 ((hur .x10 (by decide)).trans h.child0) ((hur .x11 (by decide)).trans h.child1)
    ((hur .x13 (by decide)).trans h.child2) ((hur .x15 (by decide)).trans h.child3)
  have huShared := h.toShared.of_mem ((hur .x2 (by decide)).trans h.stackReg) hum
  have hRank := hr.bind (m₂ := 335)
    (P₂ := fun _ _ _ => IterationPost (fun t (x : Fin (layerCount l) × NodeM) =>
      UnrankEntry t pk pos payload sig l x.1 x.2) 347) (by
    rintro t a c ⟨htp, hta, ht13, ht18, htr, htf, rfl⟩ _
    have htShared := huShared.of_frame ((htr .x2 (by decide)).trans huShared.stackReg) htf
      (by intro r hr; simp only [VerifyAccHtDigest.ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> decide)
      (by intro r hr; simp only [VerifyAccHtDigest.ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> decide)
    exact rank_after_digest t pk pos payload sig l a htShared htp hta
      ((htr .x9 (by decide)).trans ((hur .x9 (by decide)).trans h.index))
      ht13 ((htr .x14 (by decide)).trans hu14) ((htr .x16 (by decide)).trans hu16) ht18
      ((htr .x20 (by decide)).trans hu20) ((htr .x21 (by decide)).trans hu21)
      ((htr .x27 (by decide)).trans ((hur .x27 (by decide)).trans h.mask))
      ((htf _ (by decide)).trans (by
        rw [MachineState.getMem, hum]
        exact h.answerSlot))
      ((htf _ (by decide)).trans (by
        rw [MachineState.getMem, hum]
        exact h.headerSlot)))
  refine (SimRun.steps_then hsu hRank).conseq (by decide) ?_
  rintro t a c ⟨c', ⟨v, answer, _, c₂, ⟨_, _, _, _, _, _, rfl⟩, _, ⟨hcyc, ht⟩, _, rfl⟩, _, rfl⟩ _
  exact ⟨by simp only [ExecCost.add]; omega, ht⟩

structure LeafEntry (s : MachineState) (pk : PublicKey) (pos payload : Nat) (sig : Sig)
    (l : Fin 4) (auth0 cur : NodeM) : Prop extends Shared s pk pos payload sig where
  pc : s.pc = 0x12c8#64
  index : s.getReg .x9 = lo l.val
  cut : s.getReg .x19 = lo (VerifyAccHtClimb.cut l)
  leaf : s.getReg .x20 = lo (htLeafIdx pos l)
  tree : s.getReg .x21 = htTreeAddr pos l
  mask : s.getReg .x27 = 0xffffffff#64
  root0 : s.getReg .x10 = (packNodeM cur).1
  root1 : s.getReg .x11 = (packNodeM cur).2
  authLo : s.getMem VerifyAccHtCarry.carrySlot = (packNodeM auth0).1
  authHi : s.getReg .x8 = (packNodeM auth0).2
  answerSlot : s.getMem (stack + 24#64) = 0x1180#64
  headerSlot : s.getMem (stack + 32#64) = lo (0x1020 + 256 * l.val)

private theorem parsed_sibling (sig : Sig) (l : Fin 4) (auth0 : NodeM) (k : Nat)
    (hk : k < VerifyAccHtClimb.cut l) (hk0 : 0 < k) :
    sigMerkleNode sig (VerifyAccHtClimb.siblingIndex l k hk) =
      authFromFirst l (sig.ht l) auth0 ⟨k, hk.trans_le (VerifyAccHtClimb.cut_le_height l)⟩ := by
  fin_cases l
  · have hkb : k < 10 := hk
    interval_cases k <;> rfl
  · have hkb : k < 10 := hk
    interval_cases k <;> rfl
  · have hkb : k < 9 := hk
    interval_cases k <;> rfl
  · have hkb : k < 7 := hk
    interval_cases k <;> rfl

private theorem climb_start (s : MachineState) (pk : PublicKey) (pos payload : Nat) (sig : Sig)
    (l : Fin 4) (auth0 cur : NodeM) (h : LeafEntry s pk pos payload sig l auth0 cur) :
    ∃ t, Steps verifyImage s 7 7 t ∧ Shared t pk pos payload sig ∧
      VerifyAccHtClimb.Entry t l (htLeafIdx pos l) (htTreeAddr pos l)
        (authFromFirst l (sig.ht l) auth0) 0 cur := by
  obtain ⟨t, hs, hpc, h18, h22, h23, h24, h25, hm, hr⟩ :=
    VerifyAccHtClimb.init s l cur h.pc h.index h.cut h.mask h.root0 h.root1
  have hShared := h.toShared.of_mem ((hr .x2 (by decide)).trans h.stackReg) hm
  have hmem (a : Word) : t.getMem a = s.getMem a := by simp only [MachineState.getMem, hm]
  have hzero : authFromFirst l (sig.ht l) auth0 ⟨0, htH_pos l⟩ = auth0 := by simp [authFromFirst]
  refine ⟨t, hs, hShared, ⟨⟨hShared.stackReg, (hr .x9 (by decide)).trans h.index, h18,
    (hr .x20 (by decide)).trans h.leaf, (hr .x21 (by decide)).trans h.tree, h25,
    (hr .x27 (by decide)).trans h.mask, (hmem _).trans h.answerSlot, (hmem _).trans h.headerSlot,
    by rw [hzero]; exact (hmem _).trans h.authLo, by rw [hzero]; exact (hr .x8 (by decide)).trans h.authHi,
    ?_, hShared.data⟩, hpc, h24, h22, h23⟩⟩
  intro k hk hk0
  have hslot := hShared.slots.merkles (VerifyAccHtClimb.siblingIndex l k hk)
  change _ = (packNodeM (sigMerkleNode sig _)).1 ∧ _ = (packNodeM (sigMerkleNode sig _)).2 at hslot
  rwa [parsed_sibling sig l auth0 k hk hk0] at hslot

private theorem Shared.of_climb {s t : MachineState} {pk pos payload sig}
    (h : Shared s pk pos payload sig) (hsp : t.getReg .x2 = stack)
    (hf : MemEqOutside VerifyAccHtClimb.stepRanges s t) : Shared t pk pos payload sig :=
  h.of_frame hsp hf
    (by intro r hr
        simp only [VerifyAccHtClimb.stepRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> decide)
    (by intro r hr
        simp only [VerifyAccHtClimb.stepRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> decide)

/-- From the compressed leaf, complete a non-top layer and pass the raw root
    hash to the next WOTS digest. -/
theorem climb_nonTop (s : MachineState) (pk : PublicKey) (pos payload : Nat) (sig : Sig)
    (l next : Fin 4) (hl : l ≠ 3) (hn : next.val = l.val + 1)
    (auth0 leaf : NodeM) (h : LeafEntry s pk pos payload sig l auth0 leaf) :
    let auth := authFromFirst l (sig.ht l) auth0
    let k := htH l - 1
    let lf := htLeafIdx pos l
    SimRun verifyImage s (do
      let cur ← VerifyHtIdeal.climb l lf (htTreeAddr pos l) auth leaf k (Nat.sub_le ..)
      let p := ordered (lf / 2 ^ k) cur (auth ⟨k, by have := htH_pos l; omega⟩)
      qQuery (reqXmssNode l.val (htH l) 0 (htTreeAddr pos l) p.1 p.2)) 2200
      (fun t child c => LayerEntry t pk pos payload sig next child ∧ c.cycles ≤ 2200) := by
  dsimp only
  let lf := htLeafIdx pos l
  let auth := authFromFirst l (sig.ht l) auth0
  let k := htH l - 1
  obtain ⟨u, hsu, huShared, hu⟩ := climb_start s pk pos payload sig l auth0 leaf h
  have hlf : lf < 2 ^ htH l := Nat.mod_lt _ (by positivity)
  have hp := VerifyAccHtClimb.run_prefix u l lf (htTreeAddr pos l) auth leaf
    (hlf.trans_le (by fin_cases l <;> decide)) hu k le_rfl
  have hRun := hp.bind (m₂ := 66)
    (ideal₂ := fun cur =>
      let p := ordered (lf / 2 ^ k) cur (auth ⟨k, by dsimp [k]; have := htH_pos l; omega⟩)
      qQuery (reqXmssNode l.val (htH l) 0 (htTreeAddr pos l) p.1 p.2))
    (P₂ := fun _ _ _ t child c => LayerEntry t pk pos payload sig next child ∧ c.cycles ≤ 195) (by
    rintro v cur cv ⟨hv, hvf, _⟩ _
    have hr := VerifyAccHtClimb.last_merge v l lf (htTreeAddr pos l) auth cur hl hlf hv
    exact hr.then_steps_var (M := 10) (by
      rintro w a cw ⟨hwp, hwa, hw, hwf, hcyc⟩ _
      obtain ⟨t, hwt, htp, htIndex, ht18, hhead, ha0, ha1, ha2, ha3, htf, htr⟩ :=
        VerifyAccHtClimb.advance w l a hwp hw.stackReg hw.index hw.answerPtr hw.header hwa
      have hwShared := huShared.of_climb hw.stackReg (hvf.trans hwf)
      have htShared := hwShared.of_frame ((htr .x2 (by decide)).trans hw.stackReg) htf
        (by intro r hr; simp only [VerifyAccHtClimb.exitRanges, List.mem_singleton] at hr; subst r; decide)
        (by intro r hr; simp only [VerifyAccHtClimb.exitRanges, List.mem_singleton] at hr; subst r; decide)
      exact ⟨10, 10, t, le_rfl, hwt,
        ⟨htShared, htp, by rwa [hn], ht18, (htr .x27 (by decide)).trans hw.mask,
          (htf _ (by decide)).trans hw.answerPtr, by rwa [hn], ha0, ha1, ha2, ha3⟩,
        by simp only [ExecCost.add]; omega⟩))
  have hk : k ≤ 9 := by fin_cases l <;> decide
  refine (SimRun.steps_then hsu hRun).conseq (by omega) ?_
  rintro t a c ⟨c', ⟨_, _, c₁, c₂, ⟨_, _, h₁⟩, _, ⟨ht, h₂⟩, _, rfl⟩, _, rfl⟩ _
  exact ⟨ht, by simp only [ExecCost.add]; omega⟩

private theorem some_answer (s : MachineState) : ∃ a : BitVec 256, AnswerAt s a := by
  let a := s.getMem 0x1198#64 ++ (s.getMem 0x1190#64 ++ (s.getMem 0x1188#64 ++ s.getMem 0x1180#64))
  refine ⟨a, ?_, ?_, ?_, ?_⟩ <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [a, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show i < 64 + 64 by omega, show i < 64 + (64 + 64) by omega,
      show 64 + i < 192 by omega, show 64 + i < 128 by omega, show ¬64 + i < 64 by omega,
      show 128 + i < 192 by omega, show ¬128 + i < 128 by omega, show ¬192 + i < 192 by omega,
      show 64 + i - 64 = i by omega, show 128 + i - 128 = i by omega, show 192 + i - 192 = i by omega,
      if_true, if_false, Nat.zero_add]

/-- Retain the last layer's reduced root and enter the top-tree checker. -/
theorem climb_top (s : MachineState) (pk : PublicKey) (pos payload : Nat) (sig : Sig)
    (auth0 leaf : NodeM) (h : LeafEntry s pk pos payload sig 3 auth0 leaf) :
    SimRun verifyImage s (VerifyHtIdeal.climb 3 (htLeafIdx pos 3) (htTreeAddr pos 3)
      (authFromFirst 3 (sig.ht 3) auth0) leaf 7 (by decide)) 2200
      (fun t cur c => TopEntry t pk pos payload sig cur ∧ c.cycles ≤ 2200) := by
  obtain ⟨u, hsu, huShared, hu⟩ := climb_start s pk pos payload sig 3 auth0 leaf h
  have hp := VerifyAccHtClimb.run_prefix u 3 (htLeafIdx pos 3) (htTreeAddr pos 3)
    (authFromFirst 3 (sig.ht 3) auth0) leaf
    ((Nat.mod_lt _ (by decide : 0 < 2 ^ htH 3)).trans_le (by decide)) hu 7 (by decide)
  have hr := hp.then_steps_var (M := 17)
    (Q := fun t cur c => TopEntry t pk pos payload sig cur ∧ c.cycles ≤ 1557) (by
    rintro v cur cv ⟨hv, hvf, hcyc⟩ _
    obtain ⟨w, hvw, hwp, _, _, hwm, hwr⟩ :=
      VerifyAccHtClimb.prepare v 3 7 hv.pc hv.stackReg (by decide) hv.height hv.cutReg hv.header
    have hwShared := (huShared.of_climb hv.stackReg hvf).of_mem
      ((hwr .x2 (by decide)).trans hv.stackReg) hwm
    have hmem (a : Word) : w.getMem a = v.getMem a := by simp only [MachineState.getMem, hwm]
    obtain ⟨a, ha⟩ := some_answer w
    obtain ⟨t, hwt, htp, htIndex, _, _, _, _, _, _, htf, htr⟩ :=
      VerifyAccHtClimb.advance w 3 a hwp hwShared.stackReg ((hwr .x9 (by decide)).trans hv.index)
        ((hmem _).trans hv.answerPtr) ((hmem _).trans hv.header) ha
    have htShared := hwShared.of_frame ((htr .x2 (by decide)).trans hwShared.stackReg) htf
      (by intro r hr; simp only [VerifyAccHtClimb.exitRanges, List.mem_singleton] at hr; subst r; decide)
      (by intro r hr; simp only [VerifyAccHtClimb.exitRanges, List.mem_singleton] at hr; subst r; decide)
    let z := VerifyAccHtDigest.loopHead.res.toState t
    have htz := symRun_sound VerifyAccHtDigest.loopHead codeAt_verify_block_10f4 t htp
      (by simp [VerifyAccHtDigest.loopHead.res, Result.obligs, Oblig.all])
    have hzp : z.pc = 0x13f0#64 := by
      change (if t.getReg .x9 == 4#64 then 0x13f0#64 else 0x10fc#64) = _
      rw [htIndex]
      rfl
    have hzShared := htShared.of_mem (show z.getReg .x2 = stack from htShared.stackReg) rfl
    exact ⟨17, 17, z, le_rfl, (hvw.trans hwt).trans htz,
      ⟨hzShared, hzp, (htr .x22 (by decide)).trans ((hwr .x22 (by decide)).trans hv.curLo),
        (htr .x23 (by decide)).trans ((hwr .x23 (by decide)).trans hv.curHi)⟩,
      by simp only [ExecCost.add]; omega⟩)
  refine (SimRun.steps_then hsu hr).conseq (by decide) ?_
  rintro t cur c ⟨c', ⟨ht, hc⟩, _, rfl⟩ _
  exact ⟨ht, by simp only [ExecCost.add]; omega⟩

def wotsLeaf (l : Fin 4) (pos : Nat) (ls : HtLayerSig l) (r : Fin (layerCount l)) :
    OracleComp HashSpec NodeM := do
  let lf := htLeafIdx pos l
  let tree := htTreeAddr pos l
  let ends ← VerifyHtIdeal.endpoints l lf tree (htL l) (unrankWots l r) ls.wots
  let leaf ← qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends)
  return loNodeM leaf

def wotsBudget (l : Fin 4) : Nat := 173 * htVerifyChains l + 23200

def WotsRun (pk : PublicKey) (pos payload : Nat) (sig : Sig) (l : Fin 4) : Prop :=
  ∀ s r auth0, UnrankEntry s pk pos payload sig l r auth0 →
    SimRun verifyImage s (wotsLeaf l pos (sig.ht l) r) (wotsBudget l)
      (fun t leaf c => LeafEntry t pk pos payload sig l auth0 leaf ∧ c.cycles ≤ wotsBudget l)

private theorem wots_slots (s : MachineState) (sig : Sig) (l : Fin 4)
    (h : WireSlots.At s (sigParts sig)) (i : Fin (htL l)) :
    KeygenChainStep.SlotAt s (VerifyAccHtWotsLoop.nodes l + lo (24 * i.val)) ((sig.ht l).wots i) := by
  let j : Fin N_CHAIN := ⟨VerifyAccHtWotsCall.chainOffset l + i.val, by
    have hi := i.isLt
    fin_cases l <;>
      simp only [N_CHAIN, VerifyAccHtWotsCall.chainOffset, htL] at hi ⊢ <;> omega⟩
  have ha : WireSlots.chainAddr j = VerifyAccHtWotsLoop.nodes l + lo (24 * i.val) := by
    rw [WireSlots.chainAddr, VerifyAccHtWotsLoop.nodes, ← show lo 0x2000 = WireSlots.base from rfl,
      bv_ofNat_add, bv_ofNat_add]
    simp only [j, Nat.mul_add, Nat.add_assoc]
  have hn : (sigParts sig).chains j = (sig.ht l).wots i := by
    change sigChainNode sig j = _
    fin_cases l <;> fin_cases i <;> rfl
  simpa only [ha, hn] using h.chains j

private theorem steps_le_cycles {s t : MachineState} {n c : Nat} (h : Steps verifyImage s n c t) :
    n ≤ c := by
  induction h with
  | refl => exact le_rfl
  | @step _ _ _ i n c _ _ _ ih =>
    have hc : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> decide
    omega

private theorem wots_run (pk : PublicKey) (pos payload : Nat) (sig : Sig) (l : Fin 4) :
    WotsRun pk pos payload sig l := by
  intro s r auth0 h
  obtain ⟨n, c, hc, u, hsu, hup, husp, husave, hudigits, huf⟩ := VerifyAccHtUnrankLoop.run s l r
    h.pc h.stackReg h.layer h.digits h.rank h.data
  have hup' : u.pc = 0x1290#64 := by rw [hup, h.link]; rfl
  have hu := h.toShared.of_frame husp huf (by decide) (by decide)
  obtain ⟨v, huv, hvp, hvra, hv10, hv11, hv12, hv13, hv14, hvm, hvr⟩ := VerifyAccHtWotsCall.run u l
    (htLeafIdx pos l) (htTreeAddr pos l) hup' husp
    ((husave .x9 104 (by decide)).trans h.index)
    ((husave .x20 80 (by decide)).trans h.leaf)
    ((husave .x21 72 (by decide)).trans h.tree) hu.data
  have hv := hu.of_mem ((hvr .x2 (by decide)).trans husp) hvm
  have hin : VerifyAccHtWotsLoop.Inputs v l (unrankWots l r) (sig.ht l).wots := by
    refine ⟨?_, wots_slots v sig l hv.slots⟩
    intro i
    change (v.getByte (VerifyAccHtUnrankStore.digitAddr i.val)).zeroExtend 64 = _
    have hm (a : Word) : v.getByte a = u.getByte a := by
      simp only [MachineState.getByte, MachineState.getMem, hvm]
    rw [hm, hudigits]
    exact CommonSub.bv_ofNat_zext8 _ ((unrankWots_lt l r i).trans_le (by fin_cases l <;> decide))
  have hlf : htLeafIdx pos l < 4096 :=
    (Nat.mod_lt _ (by positivity)).trans_le (show 2 ^ htH l ≤ 4096 by fin_cases l <;> decide)
  have hr := VerifyAccHtWotsLoop.run v l (htLeafIdx pos l) (htTreeAddr pos l) r (sig.ht l).wots
    hlf hvp hv.stackReg hv10 hv11 hv12 hv13 hv14 hv.data hin
  have hn := steps_le_cycles hsu
  have hrun := SimRun.steps_then (hsu.trans huv) hr
  refine (show SimRun verifyImage s (wotsLeaf l pos (sig.ht l) r) (n + 14 + (173 * htVerifyChains l + 2600)) _
    from by simpa only [wotsLeaf, map_eq_bind_pure_comp, Function.comp_def] using hrun).conseq
    (by unfold wotsBudget; omega) ?_
  rintro t leaf cost ⟨c', ⟨htp, htsp, ht10, ht11, htf, hts, htc⟩, _, rfl⟩ _
  have ht := hv.of_frame htsp htf (by decide) (by decide)
  have hm (a : Word) (ha : ∀ range ∈ VerifyAccHtUnrankLoop.ranges, a.toNat < range.1 ∨ range.2 ≤ a.toNat)
      (hb : ∀ range ∈ VerifyAccHtWotsLoop.fullRanges, a.toNat < range.1 ∨ range.2 ≤ a.toNat) :
      t.getMem a = s.getMem a :=
    (htf a hb).trans ((show v.getMem a = u.getMem a by simp only [MachineState.getMem, hvm]).trans (huf a ha))
  refine ⟨⟨ht, htp.trans (by rw [hvra]; rfl), ?_, ?_, ?_, ?_, ?_, ht10, ht11, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hts .x9 136 (by decide), hvr .x9 (by decide), husave .x9 104 (by decide), h.index]
  · rw [hts .x19 120 (by decide), hvr .x19 (by decide), husave .x19 88 (by decide), h.cut]
    rfl
  · rw [hts .x20 112 (by decide), hvr .x20 (by decide), husave .x20 80 (by decide), h.leaf]
  · rw [hts .x21 104 (by decide), hvr .x21 (by decide), husave .x21 72 (by decide), h.tree]
  · rw [hts .x27 56 (by decide), hvr .x27 (by decide), husave .x27 24 (by decide), h.mask]
  · exact (hm _ (by decide) (by decide)).trans h.authLo
  · rw [hts .x8 144 (by decide), hvr .x8 (by decide), husave .x8 112 (by decide), h.authHi]
  · exact (hm _ (by decide) (by decide)).trans h.answerSlot
  · exact (hm _ (by decide) (by decide)).trans h.headerSlot
  · simp only [ExecCost.add, wotsBudget]
    omega

private def iteration {α : Type} (pos : Nat) (sig : Sig) (l : Fin 4) (child : BitVec 256)
    (tail : NodeM → NodeM → OracleComp HashSpec α) : OracleComp HashSpec (Option α) := do
  let a ← qQuery (reqWotsDigest l.val (htLeafIdx pos l) (sig.ht l).ctr (htTreeAddr pos l) child)
  match digestRank l (sig.ht l) a with
  | none => return none
  | some (r, auth0) =>
    let leaf ← wotsLeaf l pos (sig.ht l) r
    let result ← tail auth0 leaf
    return some result

private theorem run_iteration {α : Type} (s : MachineState) (pk : PublicKey) (pos payload : Nat)
    (sig : Sig) (l : Fin 4) (child : BitVec 256) (P : MachineState → α → Prop)
    (tail : NodeM → NodeM → OracleComp HashSpec α)
    (hp : pos < BGS_POS) (h : LayerEntry s pk pos payload sig l child)
    (hw : WotsRun pk pos payload sig l)
    (ht : ∀ t auth0 leaf, LeafEntry t pk pos payload sig l auth0 leaf →
      SimRun verifyImage t (tail auth0 leaf) 2200 (fun u result c => P u result ∧ c.cycles ≤ 2200)) :
    SimRun verifyImage s (iteration pos sig l child tail) (layerBudget l)
      (IterationPost P (layerBudget l)) := by
  let m := wotsBudget l
  have hr := (digest_to_unrank s pk pos payload sig l child hp h).bind
    (m₂ := m + 2200) (P₂ := fun _ _ _ => IterationPost P (m + 2200))
    (ideal₂ := fun
      | none => pure none
      | some (r, auth0) => do
        let leaf ← wotsLeaf l pos (sig.ht l) r
        let result ← tail auth0 leaf
        return some result) (by
    rintro u a c ⟨_, ha⟩ _
    cases a with
    | none =>
      exact (SimRun.of_steps_val (none : Option α) (Steps.refl u)).conseq (by omega)
        (by rintro _ _ _ ⟨rfl, rfl, rfl⟩ _; exact ⟨Nat.zero_le _, ha⟩)
    | some a =>
      obtain ⟨r, auth0⟩ := a
      have hw' := (hw u r auth0 ha).bind (m₂ := 2200)
        (P₂ := fun _ _ _ t result c => ∃ a : α, result = some a ∧ P t a ∧ c.cycles ≤ 2200)
        (ideal₂ := fun leaf => some <$> tail auth0 leaf) (by
        rintro t leaf cost ⟨hleaf, _⟩ _
        exact ((ht t auth0 leaf hleaf).map some).conseq le_rfl (by
          rintro t _ c ⟨b, ⟨hb, hc⟩, rfl⟩ _
          exact ⟨b, rfl, hb, hc⟩))
      simp only [map_eq_bind_pure_comp, Function.comp_def] at hw'
      exact hw'.conseq le_rfl (by
        rintro t b c ⟨_, _, c₁, c₂, ⟨_, h₁⟩, _, ⟨x, rfl, hP, h₂⟩, _, rfl⟩ _
        exact ⟨by simp only [ExecCost.add]; omega, hP⟩))
  have hbudget : 521 + (m + 2200) ≤ layerBudget l := by
    dsimp [m, wotsBudget, layerBudget]
    omega
  have hr' := hr.conseq (by omega : 380 + (m + 2200) ≤ layerBudget l) (by
    rintro t a c ⟨u, b, c₁, c₂, ⟨h₁, _⟩, _, ⟨h₂, ha⟩, _, rfl⟩ _
    exact (show IterationPost P (layerBudget l) t a (c₁.add c₂) from
      ⟨by simp only [ExecCost.add]; omega, ha⟩))
  simpa only [iteration, bind_assoc, pure_bind] using hr'

private theorem last_sibling (l : Fin 4) (ls : HtLayerSig l) (auth0 : NodeM) (hl : l ≠ 3) :
    authFromFirst l ls auth0 ⟨htH l - 1, by have := htH_pos l; omega⟩ =
      ls.auth ⟨htH l - 2, by unfold authCount; split <;>
        first | contradiction | fin_cases l <;> decide⟩ := by
  have hc : authCount l = htH l - 1 := by simp [authCount, hl]
  unfold authFromFirst
  rw [dif_pos ⟨by fin_cases l <;> decide, hc.ge⟩]
  congr 1

theorem nonTop_of_wots (pk : PublicKey) (pos payload : Nat) (sig : Sig)
    (l next : Fin 4) (hl : l ≠ 3) (hn : next.val = l.val + 1)
    (hp : pos < BGS_POS) (hw : WotsRun pk pos payload sig l) :
    NonTopRun pk pos payload sig l next hl := by
  intro s child h
  let tail := fun auth0 leaf => do
    let auth := authFromFirst l (sig.ht l) auth0
    let cur ← VerifyHtIdeal.climb l (htLeafIdx pos l) (htTreeAddr pos l) auth leaf (htH l - 1) (Nat.sub_le ..)
    let p := ordered (htLeafIdx pos l / 2 ^ (htH l - 1)) cur
      (auth ⟨htH l - 1, by have := htH_pos l; omega⟩)
    qQuery (reqXmssNode l.val (htH l) 0 (htTreeAddr pos l) p.1 p.2)
  have he : iteration pos sig l child tail = VerifyHtIdeal.layer pos l child (sig.ht l) hl := by
    simp only [iteration, VerifyHtIdeal.layer, VerifyHtIdeal.verifyPrefix, VerifyHtIdeal.verifyAfterDigest,
      bind_assoc]
    congr 1
    funext a
    cases hv : wotsValidAns l a
    · simp [digestRank, hv, pure_bind]
    · cases hc : carrySplice l (sig.ht l).authQuot (wotsPayload l a) with
      | none => simp [digestRank, hv, hc, pure_bind]
      | some n =>
        simp [digestRank, hv, hc, tail, wotsLeaf, bind_assoc, pure_bind, last_sibling l _ n hl]
  rw [← he]
  exact run_iteration s pk pos payload sig l child (fun t => LayerEntry t pk pos payload sig next)
    tail hp h hw (fun t auth0 leaf hleaf => climb_nonTop t pk pos payload sig l next hl hn auth0 leaf hleaf)

theorem last_of_wots (pk : PublicKey) (pos payload : Nat) (sig : Sig)
    (hp : pos < BGS_POS) (hw : WotsRun pk pos payload sig 3) :
    LastRun pk pos payload sig := by
  intro s child h
  let tail := fun auth0 leaf => VerifyHtIdeal.climb 3 (htLeafIdx pos 3) (htTreeAddr pos 3)
    (authFromFirst 3 (sig.ht 3) auth0) leaf 7 (by decide)
  have he : iteration pos sig 3 child tail = VerifyHtIdeal.verifyPrefix pos 3 child (sig.ht 3) := by
    simp only [iteration, VerifyHtIdeal.verifyPrefix, VerifyHtIdeal.verifyAfterDigest]
    congr 1
    funext a
    cases hv : wotsValidAns 3 a
    · simp [digestRank, hv, pure_bind]
    · cases hc : carrySplice 3 (sig.ht 3).authQuot (wotsPayload 3 a) with
      | none => simp [digestRank, hv, hc, pure_bind]
      | some n =>
        simp only [digestRank, hv, if_true, hc, Option.map_some, Bool.not_true, Bool.false_eq_true,
          if_false, tail, wotsLeaf, bind_assoc, pure_bind, show htH (3 : Fin 4) - 1 = 7 from rfl]
  rw [← he]
  exact run_iteration s pk pos payload sig 3 child (fun t => TopEntry t pk pos payload sig)
    tail hp h hw (fun t auth0 leaf hleaf => climb_top t pk pos payload sig auth0 leaf hleaf)

private theorem next {α : Type} (s : MachineState) (p : OracleComp HashSpec (Option α))
    (P : MachineState → α → Prop) (nextIdeal : α → OracleComp HashSpec Bool) (k m : Nat) (hm : 17 ≤ m)
    (left : SimRun verifyImage s p k (IterationPost P k))
    (right : ∀ t a, P t a → SimRun verifyImage t (nextIdeal a) m (VerifyAfterTail.Halts m)) :
    SimRun verifyImage s (do
      let some a ← p | return false
      nextIdeal a)
      (k + m) (VerifyAfterTail.Halts (k + m)) := by
  refine (left.bind (m₂ := m) (P₂ := fun _ _ _ => VerifyAfterTail.Halts m) ?_).conseq le_rfl ?_
  · rintro t a c ⟨_, hp⟩ _
    cases a with
    | none => exact (reject t hp).conseq hm (by
        rintro u b c ⟨hf, h5, h10, hc⟩ _
        exact ⟨hf, h5, h10, hc.trans hm⟩)
    | some a => exact right t a hp
  · rintro t a c ⟨_, _, c₁, c₂, ⟨h₁, _⟩, _, ⟨hf, h5, h10, h₂⟩, _, rfl⟩ _
    exact ⟨hf, h5, h10, Nat.add_le_add h₁ h₂⟩

/-- Compose four layer refinements with the reject and top-tree tails. -/
theorem run (s : MachineState) (pk : PublicKey) (pos payload : Nat) (sig : Sig) (child : BitVec 256)
    (hpos : pos < BGS_POS) (hpayload : payload < BGS_T_MSG)
    (h0 : NonTopRun pk pos payload sig 0 1 (by decide))
    (h1 : NonTopRun pk pos payload sig 1 2 (by decide))
    (h2 : NonTopRun pk pos payload sig 2 3 (by decide))
    (h3 : LastRun pk pos payload sig)
    (ht : LayerEntry s pk pos payload sig 0 child) :
    SimRun verifyImage s (VerifyHtIdeal.verify pk pos payload child sig)
      (layerBudget 0 + (layerBudget 1 + (layerBudget 2 + (layerBudget 3 + 2211))))
      (VerifyAfterTail.Halts (layerBudget 0 + (layerBudget 1 + (layerBudget 2 + (layerBudget 3 + 2211))))) := by
  unfold VerifyHtIdeal.verify
  have hrun := next s (VerifyHtIdeal.layer pos 0 child (sig.ht 0) (by decide))
    (fun z => LayerEntry z pk pos payload sig 1) _ (layerBudget 0) (layerBudget 1 + (layerBudget 2 + (layerBudget 3 + 2211)))
    (by decide) (h0 s child ht) (fun u c hu =>
      next u (VerifyHtIdeal.layer pos 1 c (sig.ht 1) (by decide))
        (fun z => LayerEntry z pk pos payload sig 2) _ (layerBudget 1) (layerBudget 2 + (layerBudget 3 + 2211))
        (by decide) (h1 u c hu) (fun v c hv =>
          next v (VerifyHtIdeal.layer pos 2 c (sig.ht 2) (by decide))
            (fun z => LayerEntry z pk pos payload sig 3) _ (layerBudget 2) (layerBudget 3 + 2211)
            (by decide) (h2 v c hv) (fun w c hw =>
              next w (VerifyHtIdeal.verifyPrefix pos 3 c (sig.ht 3))
                (fun z => TopEntry z pk pos payload sig) _ (layerBudget 3) 2211 (by decide) (h3 w c hw) (fun z root hz =>
                top z pk pos payload sig root hpos hpayload hz))))
  convert hrun using 1
  congr 1
  funext a
  cases a with
  | none => rfl
  | some a =>
    dsimp only
    congr 1
    funext b
    cases b with
    | none => rfl
    | some b =>
      dsimp only
      congr 1
      funext c
      cases c with
      | none => rfl
      | some c =>
        dsimp only
        congr 1
        funext d
        cases d <;> rfl

/-- Close the hypertree from layer zero once the unrank-to-leaf
    refinement is available for each layer. -/
theorem ht_and_top_of_wots (s : MachineState) (pk : PublicKey) (pos payload : Nat)
    (sig : Sig) (child : BitVec 256) (hpos : pos < BGS_POS) (hpayload : payload < BGS_T_MSG)
    (hw : ∀ l, WotsRun pk pos payload sig l) (h : LayerEntry s pk pos payload sig 0 child) :
    SimRun verifyImage s (VerifyHtIdeal.verify pk pos payload child sig) htTopBudget
      (VerifyAfterTail.Halts htTopBudget) := by
  have hr := run s pk pos payload sig child hpos hpayload
    (nonTop_of_wots pk pos payload sig 0 1 (by decide) rfl hpos (hw 0))
    (nonTop_of_wots pk pos payload sig 1 2 (by decide) rfl hpos (hw 1))
    (nonTop_of_wots pk pos payload sig 2 3 (by decide) rfl hpos (hw 2))
    (last_of_wots pk pos payload sig hpos (hw 3)) h
  refine hr.conseq (by decide) ?_
  rintro t a c ⟨hf, h5, h10, hc⟩ _
  exact ⟨hf, h5, h10, le_trans hc (by decide)⟩

/-- Execute all four hypertree layers and the top checker from the first layer entry. -/
theorem ht_and_top_spec (s : MachineState) (pk : PublicKey) (pos payload : Nat)
    (sig : Sig) (child : BitVec 256) (hpos : pos < BGS_POS) (hpayload : payload < BGS_T_MSG)
    (h : LayerEntry s pk pos payload sig 0 child) :
    SimRun verifyImage s (VerifyHtIdeal.verify pk pos payload child sig) 407000
      (VerifyAfterTail.Halts 407000) := by
  refine (ht_and_top_of_wots s pk pos payload sig child hpos hpayload (wots_run pk pos payload sig) h).conseq
    htTopBudget_le ?_
  rintro t a c ⟨hf, h5, h10, hc⟩ _
  exact ⟨hf, h5, h10, hc.trans htTopBudget_le⟩

/-- Compose a refinement of each hypertree iteration with the BGS return
    block, early-rejection epilogue, and the twelve-trial top checker. -/
theorem compose (s : MachineState) (pk : PublicKey) (pos payload : Nat) (sig : Sig) (child : BitVec 256)
    (hpos : pos < BGS_POS) (hpayload : payload < BGS_T_MSG)
    (h0 : NonTopRun pk pos payload sig 0 1 (by decide))
    (h1 : NonTopRun pk pos payload sig 1 2 (by decide))
    (h2 : NonTopRun pk pos payload sig 2 3 (by decide))
    (h3 : LastRun pk pos payload sig)
    (hInit : ∃ t, Steps verifyImage s 10 10 t ∧ LayerEntry t pk pos payload sig 0 child) :
    SimRun verifyImage s (VerifyHtIdeal.verify pk pos payload child sig) htTopBudget
      (VerifyAfterTail.Halts htTopBudget) := by
  obtain ⟨t, hs, ht⟩ := hInit
  have hr := run t pk pos payload sig child hpos hpayload h0 h1 h2 h3 ht
  refine (SimRun.steps_then hs hr).conseq le_rfl ?_
  rintro u b c ⟨c', ⟨hf, h5, h10, hc⟩, _, rfl⟩ _
  exact ⟨hf, h5, h10, Nat.add_le_add_left hc 10⟩

/-- Close a hypertree simulation at HALT and retain the complete compression
    and call counts of the oracle trace. -/
theorem execution_of_run (s : MachineState) (pk : PublicKey) (pos payload : Nat) (sig : Sig)
    (child : BitVec 256) (fuel : Nat) (hfuel : htTopBudget + 1 ≤ fuel)
    (h : SimRun verifyImage s (VerifyHtIdeal.verify pk pos payload child sig) htTopBudget
      (VerifyAfterTail.Halts htTopBudget)) :
    let ideal := VerifyHtIdeal.verify pk pos payload child sig
    let exec := Riscv.execute verifyImage fuel s
    AllQueriesBounded exec ∧
      ∀ hash : Hash,
        let e := evalWithAnswerFn hash exec
        e.exit = (if evalWithAnswerFn hash ideal then .success else .failure) ∧
          e.cycles ≤ 407000 ∧ e.compressions = qBlocks hash ideal ∧
          Spec.hashCalls hash exec = VerifyHtCost.calls hash pos child sig := by
  dsimp only
  let R : Execution → Bool → Nat → Nat → Prop := fun e accepted n _ =>
    e.exit = (if accepted then .success else .failure) ∧
      e.cycles ≤ htTopBudget + 1 ∧ e.compressions = n
  have he : ExecSim R (Riscv.execute verifyImage fuel s)
      (VerifyHtIdeal.verify pk pos payload child sig) := h.halt hfuel (by
    rintro t b c ⟨hf, h5, h10, hc⟩ _
    refine ⟨hf, h5, ?_, Nat.add_le_add_right hc 1, rfl⟩
    cases b <;> simp [h10])
  refine ⟨he.allQueriesBounded (VerifyHtCost.verify_bounded pk pos payload child sig), fun hash => ?_⟩
  obtain ⟨hx, hc, hb⟩ := he.eval hash
  exact ⟨hx, hc.trans htTopBudget_succ_le, hb, (he.hashCalls_eq hash).trans (VerifyHtCost.verify_calls hash pk pos payload child sig)⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtMain
