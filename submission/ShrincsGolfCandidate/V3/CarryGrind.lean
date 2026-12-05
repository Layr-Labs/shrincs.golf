import ShrincsGolfCandidate.V3.CarryStart
import ShrincsGolfCandidate.V3.CarryCheck

set_option Elab.async false

namespace ShrincsGolfCandidate.V3.SignHtRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

open R2a.Requests R2a.Digits R2a.BgsCode R2aSigner R2aHtLayout

shrincs_block wotsDigestSetup := pathRun {} Images.signImage 0 40 0x1bf8 hashBases

private def wotsDigestHeader (l f c : Word) : Word :=
  36 ||| (l <<< 8) ||| (f <<< 12) ||| (c <<< 24)

private theorem wotsDigestHeader_eq (l f c : Nat)
    (hl : l < 4) (hf : f < 4096) (hc : c < 2 ^ 24) :
    wotsDigestHeader (BitVec.ofNat 64 l) (BitVec.ofNat 64 f) (BitVec.ofNat 64 c) =
      w0WotsDigest l f c := by
  have hlo : 36 + l * 2 ^ 8 < 2 ^ 12 := by omega
  have hmid : 36 + l * 2 ^ 8 + f * 2 ^ 12 < 2 ^ 24 := by omega
  have hhi : 36 + l * 2 ^ 8 + f * 2 ^ 12 + c * 2 ^ 24 < 2 ^ 48 := by omega
  unfold wotsDigestHeader
  change ((BitVec.ofNat 64 36 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 f <<< 12)) ||| (BitVec.ofNat 64 c <<< 24) = _
  rw [word_or_shift 36 l 8 (by decide) (hlo.trans (by decide)),
    word_or_shift _ f 12 hlo (hmid.trans (by decide)),
    word_or_shift _ c 24 hmid (hhi.trans (by decide))]
  unfold w0WotsDigest
  rw [Nat.mod_eq_of_lt (hl.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hc]
  simp only [Nat.mul_comm l, Nat.mul_comm f, Nat.mul_comm c]

private theorem wotsDigestSetup_words (s : MachineState) (i : Fin 8) :
    MemWord (wotsDigestSetup.res.toState s) (0x2000 + 8 * i.val)
      (![wotsDigestHeader (s.getReg .x8) (s.getMem 0x2488) (s.getReg .x18), s.getReg .x9,
        s.getMem 0x2240, s.getMem 0x2248, s.getMem 0x2250, s.getMem 0x2258, 0, 0] i) := by
  fin_cases i <;> rfl

/-- Issue one WOTS_DIGEST query at the current layer and counter. -/
theorem wotsDigest_steps (h : Hash) (l : Fin 4) (tree : Word) (leaf ctr : Nat) {target : Nat}
    (child : BitVec 256)
    (s : MachineState) (hs : WotsReady l tree leaf ctr target child s) (hl : leaf < 4096) (hc : ctr ≤ (htGm l)) :
    let query := reqWotsDigest l.val leaf ctr tree child
    let t := writeHash (wotsDigestSetup.res.toState s) (h query)
    Segment h s t ⟨29, 158, 1, 1⟩ ∧ t.pc = 0x1c40 ∧ MemRoot t 0x2200 (h query) := by
  dsimp only
  have hp := Segment.ordinary h (hashBasesSteps wotsDigestSetup hs.pc hs.inputBase hs.outputBase trivial)
  have hh : Segment h (wotsDigestSetup.res.toState s)
      (writeHash (wotsDigestSetup.res.toState s) (h (reqWotsDigest l.val leaf ctr tree child)))
      ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall wotsDigestSetup s trivial rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
        (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro i
      have hw := wotsDigestSetup_words s i
      have hc0 : s.getMem 0x2240 = child.extractLsb' 0 64 := hs.childMem.1
      have hc1 : s.getMem 0x2248 = child.extractLsb' 64 64 := hs.childMem.2.1
      have hc2 : s.getMem 0x2250 = child.extractLsb' 128 64 := hs.childMem.2.2.1
      have hc3 : s.getMem 0x2258 = child.extractLsb' 192 64 := hs.childMem.2.2.2
      have hleaf : s.getMem 0x2488 = _ := hs.leafMem
      have hmax : htGm l < 2 ^ 24 := by fin_cases l <;> decide
      rw [hs.params.layer, hleaf, hs.counter, hs.treeReg, hc0, hc1, hc2, hc3,
        wotsDigestHeader_eq _ _ _ l.isLt hl (hc.trans_lt hmax)] at hw
      exact hw
  exact ⟨hp.trans hh, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

private def wotsSavedRegs : List Reg :=
  [.x12, .x8, .x9, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x10]

private structure WotsPreserved (s t : MachineState) : Prop where
  regs : ∀ r ∈ wotsSavedRegs, t.getReg r = s.getReg r
  mem : Frame s t wotsScratch

private theorem WotsPreserved.trans {s t u : MachineState} (h : WotsPreserved s t)
    (h' : WotsPreserved t u) : WotsPreserved s u :=
  ⟨fun r hr => (h'.regs r hr).trans (h.regs r hr), h.mem.trans h'.mem⟩

private theorem WotsPreserved.word {s t : MachineState} (h : WotsPreserved s t)
    {a : Nat} {w : Word} (ha : a < 2 ^ 64) (hs : ¬ wotsScratch a) (hm : MemWord s a w) :
    MemWord t a w := (h.mem a ha hs).trans hm

private theorem WotsPreserved.params {s t : MachineState} (h : WotsPreserved s t)
    {l : Fin 4} (hs : HtParams l s) : HtParams l t :=
  ⟨(h.regs _ (by decide)).trans hs.layer,
    h.word (by decide) (by decide) hs.height,
    (h.regs _ (by decide)).trans hs.width,
    h.word (by decide) (by decide) hs.widthMem,
    h.word (by decide) (by decide) hs.chains,
    (h.regs _ (by decide)).trans hs.lowChains,
    (h.regs _ (by decide)).trans hs.highChains,
    (h.regs _ (by decide)).trans hs.targetSum,
    (h.regs _ (by decide)).trans hs.counterLimit,
    h.word (by decide) (by decide) hs.sigPtr, h.word (by decide) (by decide) hs.count⟩

private theorem WotsPreserved.ready {s t : MachineState} (h : WotsPreserved s t)
    {l : Fin 4} {tree : Word} {leaf i j target : Nat} {child : BitVec 256}
    (hs : WotsReady l tree leaf i target child s)
    (hp : t.pc = 0x1bf8) (hc : t.getReg .x18 = BitVec.ofNat 64 j) :
    WotsReady l tree leaf j target child t :=
  ⟨hp, h.params hs.params, (h.regs _ (by decide)).trans hs.inputBase,
    (h.regs _ (by decide)).trans hs.outputBase,
    R2aSigner.Frame.root h.mem (by decide) (by decide) (by decide) (by decide) (by decide) hs.childMem,
    (h.regs _ (by decide)).trans hs.treeReg, h.word (by decide) (by decide) hs.treeMem,
    h.word (by decide) (by decide) hs.leafMem, hc, h.word (by decide) (by decide) hs.quotientRadix,
    h.word (by decide) (by decide) hs.payloadLimit, (congrArg BitVec.toNat (h.mem 0x10060 (by decide) (by decide))).trans hs.carry⟩

private def writesScratch (r : Result) : Bool :=
  r.st.mem.all (fun p => p.1.base.isNone && decide (wotsScratch p.1.off.toNat))

private theorem scratchFrame {r : Result} (s : MachineState) (h : writesScratch r = true) :
    Frame s (r.toState s) wotsScratch := by
  apply Frame.of_result
  intro p hp
  have hw := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  have hb : p.1.base = none := by cases he : p.1.base <;> simp_all
  simpa only [Addr.eval, hb] using hw.2

private theorem wotsDigest_preserved (s : MachineState) (answer : BitVec 256)
    (hi : s.getReg .x10 = 0x2000) (ho : s.getReg .x12 = 0x2200) :
    WotsPreserved s (writeHash (wotsDigestSetup.res.toState s) answer) := by
  refine ⟨?_, (scratchFrame s (by decide +kernel)).trans (Frame.of_hash _ answer ?_)⟩
  · intro r hr
    cases r <;> first | rfl | exact hi.symm | exact ho.symm | (simp [wotsSavedRegs] at hr)
  · intro i
    change wotsScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide

shrincs_block wotsAtLimit := symRunAux {} (signSlice 0x1cac 1) 0x1cac 1 SymState.init
shrincs_block wotsIncrement := pathRun {} Images.signImage 0x1bf8 3 0x1cb4 SymState.init


shrincs_block loadCarry := pathRun {} Images.signImage 0x1c4c 20 0x1c40 hashBases

def WotsDigits (l : Fin 4) (lo hi : Word) (s : MachineState) : Prop :=
  ∀ i : Fin (htL l), MemWord s (0x2320 + 8*i.val) (BitVec.ofNat 64 (extractDigitC l lo hi i))

private theorem saved_subset : ∀ r ∈ wotsSavedRegs, r ∈ CarryScan.keepRegs := by decide

private theorem wotsCheckDigest (h : Hash) (l : Fin 4) (lo hi : Word) (s : MachineState) (target : Nat)
    (hp : s.pc = 0x1c40) (hs : HtParams l s) (hlo : s.getMem 0x2200 = lo)
    (hhi : merkleHi (s.getMem 0x2208) (s.getMem 0x2210) = hi)
    (ib : s.getReg .x10 = 0x2000) (ob : s.getReg .x12 = 0x2200)
    (rawR : MemWord s 0x10050 (BitVec.ofNat 64 (htR l)))
    (rawP : MemWord s 0x10058 (BitVec.ofNat 64 (2^htP l)))
    (req : (s.getMem 0x10060).toNat = target) :
    ∃ t c, Segment h s t c ∧ c.Fits 230 380 0 0 ∧ WotsPreserved s t ∧
      t.getReg .x18 = s.getReg .x18 ∧ (if wotsAcceptC l lo hi target then
      t.pc = 0x1cbc ∧ WotsDigits l lo hi t else t.pc = 0x1cac) := by
  let u := loadCarry.res.toState s
  have move : Steps Images.signImage s 12 15 u := hashBasesSteps loadCarry hp ib ob trivial
  have fu : WotsPreserved s u := ⟨by
    intro r mem
    simp only [wotsSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact ib.symm | exact ob.symm,
    scratchFrame s (by decide +kernel)⟩
  let f := CarryScan.result .sign l
  let v := f.toState u
  obtain ⟨scan,ns,cs,pcv,hraw,frameV,regsV⟩ :=
    CarryScan.scan .sign l u rfl (fu.params hs).width (fu.params hs).lowChains (fu.params hs).highChains
  have hlow : u.getReg .x14 = lo := hlo
  have hhigh : u.getReg .x15 = hi := hhi
  rw [hlow,hhigh] at hraw
  have fv : WotsPreserved u v :=
    ⟨fun r mem => regsV r (saved_subset r mem),frameV.weaken (by intro a ha; right; omega)⟩
  have keep := fu.trans fv
  have setup : CarryScan.Params l v :=
    ⟨(keep.params hs).width,(keep.params hs).targetSum,
      keep.word (by decide) (by decide) rawR, keep.word (by decide) (by decide) rawP⟩
  have target_eq : (v.getMem 0x10060).toNat = target := (congrArg BitVec.toNat (keep.mem _ (by decide) (by decide))).trans req
  let g := CarryScan.guardResult .sign l
  let w := g.toState v
  obtain ⟨check,ng,cg,pcw,frameW,regsW,_,digits⟩ := CarryScan.guard .sign l lo hi v pcv hraw setup
  change w.pc = (if wotsAcceptC l lo hi (v.getMem 0x10060).toNat then _ else _) at pcw
  rw [target_eq] at pcw
  have fw : WotsPreserved v w :=
    ⟨fun r mem => regsW r (saved_subset r mem),frameW.weaken (by
       intro a ha
       have b := htL_le_23 l
       have z := htL_eq l
       simp only [CarryScan.guardWrites,CarryScan.lastAddr,reduceCtorEq,false_and,or_false] at ha
       right; omega)⟩
  have endKeep := keep.trans fw
  have countW : w.getReg .x18 = s.getReg .x18 := (regsW .x18 (by decide)).trans ((regsV .x18 (by decide)).trans rfl)
  let c : Cost := ⟨12+f.steps+g.steps,15+f.cycles+g.cycles,0,0⟩
  change f.steps ≤ 195 at ns
  change f.cycles ≤ 330 at cs
  change g.steps ≤ 21 at ng
  change g.cycles ≤ 26 at cg
  have path : Segment h s w c := Segment.ordinary h ((move.trans scan).trans check)
  by_cases acc : wotsAcceptC l lo hi target = true
  · have jump := CarryScan.jumpSteps .sign w (pcw.trans (if_pos acc))
    have fin := path.trans (Segment.ordinary h jump)
    refine ⟨_,_,fin,?_,⟨endKeep.regs,endKeep.mem⟩,countW,?_⟩
    · exact ⟨by change 12+f.steps+g.steps+1 ≤ 230; omega,
        by change 15+f.cycles+g.cycles+1 ≤ 380; omega,rfl,rfl⟩
    · rw [if_pos acc]
      refine ⟨rfl,?_⟩
      exact digits (by change wotsAcceptC l lo hi (v.getMem 0x10060).toNat = true; rwa [target_eq])
  · refine ⟨w,c,path,?_,endKeep,countW,?_⟩
    · exact ⟨by change 12+f.steps+g.steps ≤ 230; omega,
        by change 15+f.cycles+g.cycles ≤ 380; omega,rfl,rfl⟩
    · rw [if_neg acc]; exact pcw.trans (if_neg acc)

structure WotsFound (h : Hash) (l : Fin 4) (tree : Word) (leaf ctr : Nat) (child : BitVec 256)
    (s : MachineState) : Prop where
  pc : s.pc = 0x1cbc
  counter : s.getReg .x18 = BitVec.ofNat 64 ctr
  withinLimit : ctr ≤ (htGm l)
  params : HtParams l s
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200
  treeReg : s.getReg .x9 = tree
  leafMem : MemWord s 0x2488 (BitVec.ofNat 64 leaf)
  payloadLimit : MemWord s 0x10058 (BitVec.ofNat 64 (2^htP l))
  valid : let d := loNode (h (reqWotsDigest l.val leaf ctr tree child)); wotsValidC l d.1 d.2 = true
  digits : let d := loNode (h (reqWotsDigest l.val leaf ctr tree child))
    WotsDigits l d.1 d.2 s

private theorem wotsLimit_pc (s : MachineState) (l : Fin 4) (ctr : Nat) (hc : ctr ≤ (htGm l))
    (hi : s.getReg .x18 = BitVec.ofNat 64 ctr) (hmax : s.getReg .x26 = BitVec.ofNat 64 (htGm l)) :
    (wotsAtLimit.res.toState s).pc = if ctr = (htGm l) then 0x1cb0 else 0x1cb4 := by
  change (if !(s.getReg .x18 == s.getReg .x26) then (0x1cb4 : Word) else 0x1cb0) = _
  rw [hi, hmax]
  by_cases he : ctr = (htGm l)
  · simp [he]
  · have hb : htGm l < 2 ^ 64 := by fin_cases l <;> decide
    have hword := word_neNat (hc.trans_lt hb) hb he
    simp [he, hword]

def wotsTrialAccept (h : Hash) (l : Fin 4) (tree : Word) (leaf : Nat) (child : BitVec 256) (target : Nat)
    (ctr : Nat) : Bool :=
  let d := loNode (h (reqWotsDigest l.val leaf ctr tree child))
  wotsAcceptC l d.1 d.2 target

private theorem wotsTrial (h : Hash) (l : Fin 4) (tree : Word) (leaf ctr target : Nat) (child : BitVec 256)
    (s : MachineState) (hl : leaf < 4096) (hc : ctr ≤ (htGm l))
    (hs : WotsReady l tree leaf ctr target child s) :
    ∃ t c, Segment h s t c ∧ c.Fits 270 560 1 1 ∧ Frame s t wotsScratch ∧
      (if wotsTrialAccept h l tree leaf child target ctr then WotsFound h l tree leaf ctr child t
        else if ctr = (htGm l) then t.pc = 0x1cb0 else WotsReady l tree leaf (ctr + 1) target child t) := by
  let d := h (reqWotsDigest l.val leaf ctr tree child)
  let post := writeHash (wotsDigestSetup.res.toState s) d
  let lo := (loNode d).1
  let hi := (loNode d).2
  obtain ⟨hpre, hpost, hm⟩ := wotsDigest_steps h l tree leaf ctr child s hs hl hc
  have hfp := wotsDigest_preserved s d hs.inputBase hs.outputBase
  have hhi : merkleHi (post.getMem 0x2208) (post.getMem 0x2210) = hi := by
    rw [show post.getMem 0x2208 = d.extractLsb' 64 64 from hm.2.1,
      show post.getMem 0x2210 = d.extractLsb' 128 64 from hm.2.2.1]
    exact merkleHelper_hi d
  obtain ⟨t, c, ht, hcost, hf, hctr, hend⟩ :=
    wotsCheckDigest h l lo hi post target hpost (hfp.params hs.params) hm.1 hhi rfl rfl
      (hfp.word (by decide) (by decide) hs.quotientRadix) (hfp.word (by decide) (by decide) hs.payloadLimit)
      ((congrArg BitVec.toNat (hfp.mem _ (by decide) (by decide))).trans hs.carry)
  have hkeep := hfp.trans hf
  have hcounter : t.getReg .x18 = BitVec.ofNat 64 ctr := hctr.trans hs.counter
  have hseg := hpre.trans ht
  have hcost' := Cost.Fits.add (show (⟨29, 158, 1, 1⟩ : Cost).Fits 29 158 1 1 by decide) hcost
  change (if wotsTrialAccept h l tree leaf child target ctr then _ else _) at hend
  by_cases ha : wotsTrialAccept h l tree leaf child target ctr = true
  · rw [if_pos ha] at hend
    have hfound : WotsFound h l tree leaf ctr child t :=
      ⟨hend.1, hcounter, hc, hkeep.params hs.params,
        (hkeep.regs _ (by decide)).trans hs.inputBase, (hkeep.regs _ (by decide)).trans hs.outputBase,
        (hkeep.regs _ (by decide)).trans hs.treeReg, hkeep.word (by decide) (by decide) hs.leafMem,
        hkeep.word (by decide) (by decide) hs.payloadLimit, (Bool.and_eq_true_iff.mp ha).1, hend.2⟩
    exact ⟨t, _, hseg, hcost'.relax (by decide) (by decide), hkeep.mem, if_pos ha ▸ hfound⟩
  · rw [if_neg ha] at hend
    let v := wotsAtLimit.res.toState t
    have hv := Segment.ordinary h (signBlockSteps wotsAtLimit (s := t)
      (signSlice_code (by decide) (by decide) (by decide)) (hend ▸ SymState.init_toState t) trivial)
    have hvCost : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
    have hv' : WotsPreserved t v := ⟨by intro r _; cases r <;> rfl, Frame.refl _ _⟩
    have hpcv := wotsLimit_pc t l ctr hc hcounter (hkeep.params hs.params).counterLimit
    by_cases hlast : ctr = (htGm l)
    · refine ⟨v, _, hseg.trans hv, (hcost'.add hvCost).relax (by decide) (by decide),
        (hkeep.trans hv').mem, ?_⟩
      rw [if_neg ha, if_pos hlast]
      exact hpcv.trans (if_pos hlast)
    · have hpc : v.pc = 0x1cb4 := hpcv.trans (if_neg hlast)
      let u := wotsIncrement.res.toState v
      have hu := Segment.ordinary h (blockSteps wotsIncrement hpc trivial)
      have huCost : (⟨2, 2, 0, 0⟩ : Cost).Fits 2 2 0 0 := by decide
      have hfu : WotsPreserved v u := by
        refine ⟨?_, Frame.refl _ _⟩
        intro r hr
        cases r <;> first | rfl | (simp [wotsSavedRegs] at hr)
      have hfinal := (hkeep.trans hv').trans hfu
      have hcu : u.getReg .x18 = BitVec.ofNat 64 (ctr + 1) := by
        change t.getReg .x18 + 1 = _
        rw [hcounter]
        exact word_addNat ctr 1
      refine ⟨u, _, (hseg.trans hv).trans hu, ((hcost'.add hvCost).add huCost).relax
        (by decide) (by decide), hfinal.mem, ?_⟩
      rw [if_neg ha, if_neg hlast]
      exact hfinal.ready hs rfl hcu

/-- Grind WOTS_DIGEST until the first acceptance or exhaustion of the layer counter. -/
theorem findCtrAux_r2a (p : Nat → Bool) :
    ∀ fuel i, R2a.Spec.findCtrAux p fuel i = V3.Spec.findCtrAux p fuel i
  | 0, _ => rfl
  | fuel + 1, i => by
    simp only [R2a.Spec.findCtrAux, V3.Spec.findCtrAux, findCtrAux_r2a p fuel (i + 1)]

theorem findCtrSteps_r2a (p : Nat → Bool) :
    ∀ fuel i, R2a.Spec.findCtrSteps p fuel i = V3.Spec.findCtrSteps p fuel i
  | 0, _ => rfl
  | fuel + 1, i => by
    simp only [R2a.Spec.findCtrSteps, V3.Spec.findCtrSteps, findCtrSteps_r2a p fuel (i + 1)]

theorem wotsGrind (h : Hash) (l : Fin 4) (tree : Word) (leaf target : Nat) (child : BitVec 256) (s : MachineState)
    (hl : leaf < 4096) (hs : WotsReady l tree leaf 0 target child s) :
    let tries := R2a.Spec.findCtrSteps (wotsTrialAccept h l tree leaf child target) ((htGm l) + 1) 0
    ∃ t c, Segment h s t c ∧ c.Fits (270 * tries) (560 * tries) tries tries ∧
      Frame s t (fun a => (0x2000 ≤ a ∧ a < 0x2220) ∨ (0x2320 ≤ a ∧ a < 0x23d8)) ∧
      match R2a.Spec.findWotsCtrF h l leaf tree child target with
      | none => t.pc = 0x1cb0
      | some ctr => WotsFound h l tree leaf ctr child t := by
  let accept := wotsTrialAccept h l tree leaf child target
  let ready := fun i t => Frame s t wotsScratch ∧ WotsReady l tree leaf i target child t
  let found := fun i t => Frame s t wotsScratch ∧ WotsFound h l tree leaf i child t
  let failed := fun t : MachineState => Frame s t wotsScratch ∧ t.pc = 0x1cb0
  have step (i : Nat) (t : MachineState) (hi : i ≤ (htGm l)) (ht : ready i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 270 560 1 1 ∧
        (if accept i then found i u else if i = (htGm l) then failed u else ready (i + 1) u) := by
    obtain ⟨u, c, hu, hcost, hframe, hend⟩ := wotsTrial h l tree leaf i target child t hl hi ht.2
    refine ⟨u, c, hu, hcost, ?_⟩
    have hf := ht.1.trans hframe
    dsimp only [accept, ready, found, failed]
    by_cases ha : wotsTrialAccept h l tree leaf child target i = true
    · rw [if_pos ha] at hend ⊢
      exact ⟨hf, hend⟩
    · rw [if_neg ha] at hend ⊢
      by_cases he : i = (htGm l)
      · rw [if_pos he] at hend ⊢
        exact ⟨hf, hend⟩
      · rw [if_neg he] at hend ⊢
        exact ⟨hf, hend⟩
  obtain ⟨t, c, ht, hc, he⟩ := grindLoop h accept (htGm l) 270 560 ready found failed step
    (htGm l) 0 s (Nat.zero_add _) ⟨Frame.refl _ _, hs⟩
  rw [← findCtrSteps_r2a] at hc
  rw [← findCtrAux_r2a] at he
  change match R2a.Spec.findWotsCtrF h l leaf tree child target with
    | none => failed t
    | some ctr => found ctr t at he
  refine ⟨t, c, ht, hc, ?_⟩
  cases hcase : R2a.Spec.findWotsCtrF h l leaf tree child target <;> rw [hcase] at he <;> exact he


end ShrincsGolfCandidate.V3.SignHtRefinement
