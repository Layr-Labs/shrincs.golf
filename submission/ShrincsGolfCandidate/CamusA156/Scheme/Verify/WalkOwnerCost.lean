-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkOwnerMerkle
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkRingOffsets
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.MergeCompact
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkBeforeSteps
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntrySlice
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalUnrank
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Security.PolySigner
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.HTTables
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option linter.all false
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
section
namespace A156.VerifyWalk.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.KeyExit A156.Trace
variable {s t : MachineState} {d : Draw} {i j n : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2738} {pair : Pair}
    {p : Position} {idx : Nat}
attribute [local irreducible] A156.Trace.play A156.Fts.ftsClimb
def lastIdx (d : Draw):=d.owner.val / 2^top d.pos
def ownerSteps (d : Draw) :=
 61 + tally stepCount (top d.pos) 0 d.owner.val + lastCost (lastIdx d)
def ownerCost (d : Draw) :=
 196 + tally stepCost (top d.pos) 0 d.owner.val + lastCost (lastIdx d)
theorem owner_plan (oracle : Hash) (d : Draw) (v : Codec.CodecValue) (pair : Pair) :
  let q : HashSpec.Domain:=firstQ d v pair
  let k:=top d.pos
  let rest:=play oracle (ftsClimb d v k 0 d.owner.val (project 120 (oracle q)))
  play oracle (Sub.climb d v pair) =
   ((q,oracle q)::rest.1,orient (lastIdx d) rest.2 (sibAt d.pos v k rest.2)):=by
 simp only [Sub.climb,play_link,step120,play,List.append_nil]
 rfl
theorem log_eq (p : Position) : 1+top p=uLog p:=by
 have:=uLog_bounds p
 unfold top
 omega
theorem entire (oracle : Hash) (b : Backing s m pk sig v z)
  (r : Sub.PairReady s (readDraw z) 0 pair) :
  let d:=readDraw z
  let job:=play oracle (Sub.climb d v pair)
  ∃ t,Walk verifyImage oracle s t job.1 (ownerSteps d) (ownerCost d) (uLog d.pos) ∧
   Preserves s t∧t.getReg .x29=word (2^64-1)∧PairGate t d.pos (top d.pos) job.2:=by
 obtain ⟨u,p,w,e⟩:=Live.opening_walk oracle b r
 let d:=readDraw z
 obtain ⟨v1,l,w1,g⟩:=Live.climbed (d:=d) oracle (data_keep b.live w.safe) (top d.pos) e
  (Nat.zero_add _) (owner_limit _)
 obtain ⟨t,f,w2,out⟩:=Live.final_pair (data_keep b.live (w.trans w1).safe) g rfl
  (lt_of_le_of_lt (Nat.div_le_self _ _) (owner_limit _))
 dsimp only
 rw [owner_plan]
 refine ⟨t,?_,(w.trans w1).trans w2,out⟩
 have path:=(p.trans l).trans (.ordinary f)
 simp only [List.append_nil,Nat.add_zero,List.cons_append,List.nil_append,log_eq] at path
 exact path
end A156.VerifyWalk.Owner
end
section
namespace A156.VerifyHT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon A156.Paid A156.Trace
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Cached A156.KeyExit
open A156.VerifyWalk A156.LinkedDecode A156.CodecMachine A156.Clock.Local.Layer A156.Flow A156.KG.Chain
attribute [local irreducible] keygenImage scanImage verifyImage Riscv.execute
 A156.Port.reference A156.Trace.play
theorem getReg_x0_eq (s : MachineState) : s.getReg .x0=0#64:=rfl
theorem getReg_setReg_ite (s : MachineState) (r r' : Reg) (v : Word) :
   (s.setReg r v).getReg r' = if r' = .x0 then 0 else if r' = r then v else s.getReg r' := by
 by_cases h0 : r' = .x0
 · subst h0; rfl
 · by_cases he : r' = r
   · subst he; rw [if_neg h0,if_pos rfl,getReg_setReg_self s h0 v]
   · rw [if_neg h0,if_neg he,getReg_setReg_ne s (Ne.symm he) v]
structure DrawPos (s : MachineState) (p : Sampling.Position) : Prop where
 leaf : ∀ l : Layer,
  s.getWord32 (word (0xfbc310 + 4 * l.val))=BitVec.ofNat 32 (leafAt p l)
 tree : ∀ l : Layer,
  s.getMem (word (0xfbc348 + 8 * l.val))=word (treeAt p l)
private theorem extractWord32_merge_w (w : Word) (off : Nat) (hoff : off=0∨off=4)
   (v : Word) :
   extractWord32 (StoreKind.w.merge w off v) (off / 4)=BitVec.truncate 32 v:=by
 have hm : ∀ i < 32,(0xffffffff#64 : Word).getLsbD i=true:=by decide
 rcases hoff with rfl | rfl
 · apply BitVec.eq_of_getLsbD_eq; intro i hi
   simp only [StoreKind.merge,extractWord32,replaceWord32,BitVec.truncate,BitVec.zeroExtend,
     BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
     BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
   have hmi : (4294967295#64 : Word).getLsbD i=true:=hm i hi
   simp [show i < 64 by omega,hi,hmi]
 · apply BitVec.eq_of_getLsbD_eq; intro i hi
   simp only [StoreKind.merge,extractWord32,replaceWord32,BitVec.truncate,BitVec.zeroExtend,
     BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
     BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
   have h1 : 32 + i < 64:=by omega
   have h2 : ¬ (32 + i < 32):=by omega
   have h3 : 32 + i - 32=i:=by omega
   simp [h1,h2,h3,hi,hm i hi,show i < 64 by omega]
private theorem extractWord32_merge_w_ne (w : Word) (v : Word) :
  extractWord32 (StoreKind.w.merge w 4 v) 0=extractWord32 w 0:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [StoreKind.merge,extractWord32,replaceWord32,BitVec.truncate,BitVec.zeroExtend,
  BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
  BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have h1 : i < 64:=by omega
 have h2 : i < 32:=hi
 simp [h1,h2]
private theorem truncate_word (n : Nat) : BitVec.truncate 32 (word n)=BitVec.ofNat 32 n:=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.truncate,BitVec.toNat_setWidth,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
 rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
private theorem positionWord_lt (p : Sampling.Position) : positionWord p < 2 ^ 64:=by
 have h0:=p.f0.isLt
 have h1:=p.f1.isLt
 have h2:=p.f2.isLt
 have h3:=p.f3.isLt
 unfold positionWord
 omega
theorem DrawPos.of_saved_packed {s : MachineState} {p : Sampling.Position}
    (heven : ∃ w,s.getMem (word 0xfbc310) =
      StoreKind.w.merge (StoreKind.w.merge w 0 (word p.f0.val)) 4 (word p.f1.val))
    (hodd : ∃ w,s.getMem (word 0xfbc318) =
      StoreKind.w.merge (StoreKind.w.merge w 0 (word p.f2.val)) 4 (word p.f3.val))
    (hpos9 : s.getMem (word 0xfbc348)=word (positionWord p) >>> (9 : Nat))
    (hpos19 : s.getMem (word 0xfbc350)=word (positionWord p) >>> (19 : Nat))
    (hf3 : s.getMem (word 0xfbc358)=word p.f3.val)
    (hlast : s.getMem (word 0xfbc360)=0) :
    DrawPos s p:=by
  rcases heven with ⟨we,hwe⟩
  rcases hodd with ⟨wo,hwo⟩
  constructor
  · intro l
    fin_cases l
    · change extractWord32 (s.getMem (word 0xfbc310)) 0=BitVec.ofNat 32 p.f0.val
      rw [hwe,extractWord32_merge_w_ne,extractWord32_merge_w _ 0 (.inl rfl),truncate_word]
    · change extractWord32 (s.getMem (word 0xfbc310)) 1=BitVec.ofNat 32 p.f1.val
      rw [hwe,extractWord32_merge_w _ 4 (.inr rfl),truncate_word]
    · change extractWord32 (s.getMem (word 0xfbc318)) 0=BitVec.ofNat 32 p.f2.val
      rw [hwo,extractWord32_merge_w_ne,extractWord32_merge_w _ 0 (.inl rfl),truncate_word]
    · change extractWord32 (s.getMem (word 0xfbc318)) 1=BitVec.ofNat 32 p.f3.val
      rw [hwo,extractWord32_merge_w _ 4 (.inr rfl),truncate_word]
  · intro l
    have hp:=positionWord_lt p
    have h0:=p.f0.isLt; have h1:=p.f1.isLt; have h2:=p.f2.isLt; have h3:=p.f3.isLt
    fin_cases l
    · change s.getMem (word 0xfbc348)=word (p.f1.val + 1024 * p.f2.val + 524288 * p.f3.val)
      rw [hpos9]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,word_toNat hp,
          word_toNat (by omega)]
      unfold positionWord; omega
    · change s.getMem (word 0xfbc350)=word (p.f2.val + 512 * p.f3.val)
      rw [hpos19]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,word_toNat hp,
          word_toNat (by omega)]
      unfold positionWord; omega
    · exact hf3
    · exact hlast
def HTScratch (a : Word) : Prop :=
 (0xfbc288 ≤ a.toNat∧a.toNat < 0xfbc2c0) ∨
 (0xfbc2d0 ≤ a.toNat∧a.toNat < 0xfbc2e0) ∨
 (0xfbc2e8 ≤ a.toNat∧a.toNat < 0xfbc310) ∨
 (0xfbc3f0 ≤ a.toNat∧a.toNat < 0xfbc410) ∨
 (0xfbd3f8 ≤ a.toNat∧a.toNat < 0xfbd438)
def htUntouchedReg (r : Reg) : Bool :=
 match r with
 | .x2 | .x3 | .x4 | .x8 | .x13 | .x14 | .x19 | .x20 | .x23 | .x26 | .x27 | .x29=>true
 | _=>false
structure HTPreserves (s t : MachineState) : Prop where
 mem : ∀ a : Word,¬ HTScratch a→ t.getMem a=s.getMem a
 reg : ∀ r : Reg,htUntouchedReg r=true→ t.getReg r=s.getReg r
theorem HTPreserves.refl (s : MachineState) : HTPreserves s s :=
 ⟨fun _ _=>rfl,fun _ _=>rfl⟩
theorem HTPreserves.trans {s t u : MachineState}
    (h1 : HTPreserves s t) (h2 : HTPreserves t u) : HTPreserves s u :=
  ⟨fun a ha=>(h2.mem a ha).trans (h1.mem a ha),
   fun r hr=>(h2.reg r hr).trans (h1.reg r hr)⟩
theorem HTPreserves.setPC {s t : MachineState} (h : HTPreserves s t) (pc : Word) :
    HTPreserves s (t.setPC pc):=⟨h.mem,h.reg⟩
theorem HTPreserves.setReg {s t : MachineState} (h : HTPreserves s t)
    {r : Reg} (hr : htUntouchedReg r=false) (v : Word) :
    HTPreserves s (t.setReg r v):=by
  refine ⟨?_,?_⟩
  · intro a ha
    unfold MachineState.setReg
    split <;> exact h.mem a ha
  · intro r' hr'
    have hne : r ≠ r' := by intro he; subst he; rw [hr] at hr'; cases hr'
    rw [getReg_setReg_ne _ hne v]
    exact h.reg r' hr'
theorem HTPreserves.setMem {s t : MachineState} (h : HTPreserves s t)
    {a : Word} (ha : HTScratch a) (v : Word) :
    HTPreserves s (t.setMem a v):=by
  refine ⟨?_,h.reg⟩
  intro a' ha'
  have hne : a' ≠ a := by intro he; subst he; exact ha' ha
  rw [MachineState.getMem_setMem_ne hne]
  exact h.mem a' ha'
theorem HTPreserves.setByte {s t : MachineState} (h : HTPreserves s t)
    {a : Word} (ha : HTScratch (alignToDword a)) (b : BitVec 8) :
    HTPreserves s (t.setByte a b) :=
  h.setMem ha _
theorem HTPreserves.getByte {s t : MachineState} (h : HTPreserves s t)
    {a : Word} (ha : ¬ HTScratch (alignToDword a)) :
    t.getByte a=s.getByte a:=by
  simp only [MachineState.getByte]
  rw [h.mem (alignToDword a) ha]
theorem HTPreserves.getWord32 {s t : MachineState} (h : HTPreserves s t)
    {a : Word} (ha : ¬ HTScratch (alignToDword a)) :
    t.getWord32 a=s.getWord32 a:=by
  simp only [MachineState.getWord32]
  rw [h.mem (alignToDword a) ha]
theorem HTPreserves.outside_kept {s t : MachineState} (h : HTPreserves s t) :
    Entry.Outside 0xfbc288 0xfbd438 s t:=by
  intro a ha
  apply h.mem a
  unfold HTScratch
  omega
theorem HTPreserves.kept {s t : MachineState} {m : ShrincsGolf.Message}
    {pk : PublicKey} {sig : Bytes 2738}
    (h : HTPreserves s t) (hk : Entry.Kept s m pk sig) :
    Entry.Kept t m pk sig :=
  hk.keep h.outside_kept (by decide) (by decide)
theorem HTPreserves.wire {s t : MachineState} {v : Codec.CodecValue}
    (h : HTPreserves s t) (hw : Wire v s) : Wire v t:=by
  have hmem : ∀ a : Word,0xfbc450 ≤ a.toNat→ a.toNat < 0xfbd350→ t.getMem a=s.getMem a:=by
    intro a h1 h2
    apply h.mem a
    unfold HTScratch; omega
  have hbyte : ∀ a : Word,0xfbc450 ≤ a.toNat→ a.toNat < 0xfbd350→ t.getByte a=s.getByte a:=by
    intro a h1 h2
    apply h.getByte
    unfold HTScratch; rw [alignToDword_toNat]; omega
  constructor
  · exact (hmem _ (by decide) (by decide)).trans hw.salt0
  · exact (hmem _ (by decide) (by decide)).trans hw.salt1
  · intro k; exact (hmem _ (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega) (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega)).trans (hw.chainLo k)
  · intro k; exact (hmem _ (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega) (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega)).trans (hw.chainHi k)
  · intro k; exact (hmem _ (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega) (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega)).trans (hw.chainTop k)
  · intro k; exact (hmem _ (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega) (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega)).trans (hw.stream k)
  · intro k; exact (hbyte _ (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega) (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega)).trans (hw.matched k)
  · intro k; exact (hbyte _ (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega) (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega)).trans (hw.nonce k)
  · intro k; exact (hmem _ (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega) (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega)).trans (hw.quotLo k)
  · intro k; exact (hmem _ (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega) (by rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega)).trans (hw.quotHi k)
theorem HTPreserves.staticData {s t : MachineState} (h : HTPreserves s t) (hs : StaticData s) :
    StaticData t:=by
  intro k hk
  have ha:=(aligned_data k hk).2
  exact (h.mem _ (by unfold HTScratch; omega)).trans (hs k hk)
theorem HTPreserves.withData {s t : MachineState} {v : Codec.CodecValue}
    (h : HTPreserves s t) (hd : WithData v s) : WithData v t :=
  ⟨h.wire hd.1,h.staticData hd.2⟩
theorem HTPreserves.drawPos {s t : MachineState} {p : Sampling.Position}
    (h : HTPreserves s t) (hd : DrawPos s p) : DrawPos t p:=by
  constructor
  · intro l
    have ha : ¬ HTScratch (alignToDword (word (0xfbc310 + 4 * l.val))):=by
      unfold HTScratch; rw [alignToDword_toNat,word_toNat (by omega)]; omega
    exact (h.getWord32 ha).trans (hd.leaf l)
  · intro l
    have ha : ¬ HTScratch (word (0xfbc348 + 8 * l.val)):=by
      unfold HTScratch; rw [word_toNat (by omega)]; omega
    exact (h.mem _ ha).trans (hd.tree l)
structure HTEntryFrame (s : MachineState) (p : Sampling.Position) (v : Codec.CodecValue)
  (l : Layer) (pair : Pair) (streamBit streamSlot : Word) : Prop where
 pc : s.pc=0x2748
 sp : s.getReg .x2=word 0xfbc250
 drawPtr : s.getReg .x6=word 0xfbc310
 bit : s.getReg .x7=streamBit
 qBase : s.getReg .x13=word 0xfbd360
 p0Lo : s.getReg .x16 = pair.1.extractLsb' 0 64
 p0Hi : s.getReg .x17 = pair.1.extractLsb' 64 64
 p0Bound : pair.1.toNat < 2 ^ 128
 p1Lo : s.getReg .x12 = pair.2.extractLsb' 0 64
 p1Hi : s.getReg .x11 = pair.2.extractLsb' 64 64
 p1Bound : pair.2.toNat < 2 ^ 128
 stride : s.getReg .x20=word 48
 layersBase : s.getReg .x22=word 0xfbd768
 slot : s.getReg .x24=streamSlot
 layer : s.getReg .x28=word l.val
 negOne : s.getReg .x29=word (2 ^ 64 - 1)
 one : s.getReg .x31=word 1
 kLimit : s.getMem (word 0xfbc2c0)=word 98689
 draw : DrawPos s p
 data : WithData v s
structure HTRecoverEntry (s : MachineState) (p : Sampling.Position) (v : Codec.CodecValue)
  (l : Layer) (z : BitVec 256) (streamBit streamSlot : Word) : Prop where
 pc : s.pc=0x2b60
 sp : s.getReg .x2=word 0xfbc250
 x1_w : s.getReg .x1=word (alphabet l)
 x6_a : s.getReg .x6=word (lengthAt l - 7)
 x10_a : s.getReg .x10=word (lengthAt l - 7)
 x24_n : s.getReg .x24=word (lengthAt l)
 x25_fold : s.getReg .x25=word ((lengthAt l - 6) / 2)
 x30_layer : s.getReg .x30=word (0xfbd768 + 48 * l.val)
 x31_ds : s.getReg .x31=word 0xfbc2fa
 slot_l1 : s.getMem (word 0xfbc288)=word (l.val + 1)
 first_hi : s.getMem (word 0xfbc290)=word (joinAt v (layerSlot l) (grant l z) / 2 ^ 64)
 first_lo : s.getMem (word 0xfbc298)=word (joinAt v (layerSlot l) (grant l z) % 2 ^ 64)
 saved_slot : s.getMem (word 0xfbc2a0)=streamSlot
 saved_bit : s.getMem (word 0xfbc2a8)=streamBit
 saved_halfA : s.getMem (word 0xfbc2b0)=word ((lengthAt l + 1) / 2)
 saved_layerPtr : s.getMem (word 0xfbc2d0)=word (0xfbd768 + 48 * l.val)
 saved_layer : s.getMem (word 0xfbc2d8)=word l.val
 saved_leafPtr : s.getMem (word 0xfbc2e8)=word (0xfbc310 + 4 * l.val)
 saved_treePtr : s.getMem (word 0xfbc2f0)=word (0xfbc348 + 8 * l.val)
 ds_bytes : ∀ j : Nat,j < lengthAt l→
  s.getByte (word (0xfbc2fa + j))=BitVec.ofNat 8 ((unrank l (rank l z)).getD j 0)
 kLimit : s.getMem (word 0xfbc2c0)=word 98689
 draw : DrawPos s p
 data : WithData v s
def layerHighBound : Layer→ Nat
 | 0=>197 | 1=>190 | 2=>211 | 3=>208
private theorem quot_parts_104 (lo hi rad : Nat) (hlo : lo < 2 ^ 104) (hhi : hi < rad)
  (hrad : rad ≤ 212) :
  (lo / 2 ^ 64 + hi * 2 ^ 40) % 2 ^ 64 < rad * 2 ^ 40 ∧
  lo % 2 ^ 64 % 2 ^ 64 + 2 ^ 64 * ((lo / 2 ^ 64 + hi * 2 ^ 40) % 2 ^ 64)=2 ^ 104 * hi + lo:=by
 have h1 : lo / 2 ^ 64 + hi * 2 ^ 40 < rad * 2 ^ 40:=by omega
 have h2 : lo / 2 ^ 64 + hi * 2 ^ 40 < 2 ^ 64:=by omega
 rw [Nat.mod_mod,Nat.mod_eq_of_lt h2]
 omega
theorem quot_layer_pair {s : MachineState} {v : Codec.CodecValue}
    (wire : Wire v s) (l : Layer) :
    let lo:=s.getMem (word (0xfbd300 + 16 * (l.val + 1)))
    let hi:=s.getMem (word (0xfbd308 + 16 * (l.val + 1)))
    hi.toNat < layerHighBound l * 2 ^ 40 ∧
    lo.toNat + 2 ^ 64 * hi.toNat=(v.quot (layerSlot l)).value:=by
  fin_cases l
  · change (s.getMem (word (0xfbd308 + 16 * 1))).toNat < 197 * 2 ^ 40 ∧
      (s.getMem (word (0xfbd300 + 16 * 1))).toNat + 2 ^ 64 * (s.getMem (word (0xfbd308 + 16 * 1))).toNat =
        2 ^ 104 * (v.quot .layer0).hi.val + (v.quot .layer0).lo.val
    have hl : s.getMem (word (0xfbd300 + 16 * 1)) =
        (UInt64.ofNat ((v.quot .layer0).lo.val % 2 ^ 64)).toBitVec :=
      (wire.quotLo ⟨1, by decide⟩).trans (congrArg UInt64.toBitVec
        (show (toWireABI v).quotLo ⟨1, by decide⟩ =
          UInt64.ofNat ((v.quot .layer0).lo.val % 2 ^ 64) from rfl))
    have hh : s.getMem (word (0xfbd308 + 16 * 1)) =
        (UInt64.ofNat ((v.quot .layer0).lo.val / 2 ^ 64 + (v.quot .layer0).hi.val * 2 ^ 40)).toBitVec :=
      (wire.quotHi ⟨1, by decide⟩).trans (congrArg UInt64.toBitVec
        (show (toWireABI v).quotHi ⟨1, by decide⟩ =
          UInt64.ofNat ((v.quot .layer0).lo.val / 2 ^ 64 + (v.quot .layer0).hi.val * 2 ^ 40) from rfl))
    rw [hl,hh]
    simp only [UInt64.toNat_toBitVec,UInt64.toNat_ofNat']
    exact quot_parts_104 (v.quot .layer0).lo.val (v.quot .layer0).hi.val 197
      (v.quot .layer0).lo.isLt (v.quot .layer0).hi.isLt (by decide)
  · change (s.getMem (word (0xfbd308 + 16 * 2))).toNat < 190 * 2 ^ 40 ∧
      (s.getMem (word (0xfbd300 + 16 * 2))).toNat + 2 ^ 64 * (s.getMem (word (0xfbd308 + 16 * 2))).toNat =
        2 ^ 104 * (v.quot .layer1).hi.val + (v.quot .layer1).lo.val
    have hl : s.getMem (word (0xfbd300 + 16 * 2)) =
        (UInt64.ofNat ((v.quot .layer1).lo.val % 2 ^ 64)).toBitVec :=
      (wire.quotLo ⟨2, by decide⟩).trans (congrArg UInt64.toBitVec
        (show (toWireABI v).quotLo ⟨2, by decide⟩ =
          UInt64.ofNat ((v.quot .layer1).lo.val % 2 ^ 64) from rfl))
    have hh : s.getMem (word (0xfbd308 + 16 * 2)) =
        (UInt64.ofNat ((v.quot .layer1).lo.val / 2 ^ 64 + (v.quot .layer1).hi.val * 2 ^ 40)).toBitVec :=
      (wire.quotHi ⟨2, by decide⟩).trans (congrArg UInt64.toBitVec
        (show (toWireABI v).quotHi ⟨2, by decide⟩ =
          UInt64.ofNat ((v.quot .layer1).lo.val / 2 ^ 64 + (v.quot .layer1).hi.val * 2 ^ 40) from rfl))
    rw [hl,hh]
    simp only [UInt64.toNat_toBitVec,UInt64.toNat_ofNat']
    exact quot_parts_104 (v.quot .layer1).lo.val (v.quot .layer1).hi.val 190
      (v.quot .layer1).lo.isLt (v.quot .layer1).hi.isLt (by decide)
  · change (s.getMem (word (0xfbd308 + 16 * 3))).toNat < 211 * 2 ^ 40 ∧
      (s.getMem (word (0xfbd300 + 16 * 3))).toNat + 2 ^ 64 * (s.getMem (word (0xfbd308 + 16 * 3))).toNat =
        2 ^ 104 * (v.quot .layer2).hi.val + (v.quot .layer2).lo.val
    have hl : s.getMem (word (0xfbd300 + 16 * 3)) =
        (UInt64.ofNat ((v.quot .layer2).lo.val % 2 ^ 64)).toBitVec :=
      (wire.quotLo ⟨3, by decide⟩).trans (congrArg UInt64.toBitVec
        (show (toWireABI v).quotLo ⟨3, by decide⟩ =
          UInt64.ofNat ((v.quot .layer2).lo.val % 2 ^ 64) from rfl))
    have hh : s.getMem (word (0xfbd308 + 16 * 3)) =
        (UInt64.ofNat ((v.quot .layer2).lo.val / 2 ^ 64 + (v.quot .layer2).hi.val * 2 ^ 40)).toBitVec :=
      (wire.quotHi ⟨3, by decide⟩).trans (congrArg UInt64.toBitVec
        (show (toWireABI v).quotHi ⟨3, by decide⟩ =
          UInt64.ofNat ((v.quot .layer2).lo.val / 2 ^ 64 + (v.quot .layer2).hi.val * 2 ^ 40) from rfl))
    rw [hl,hh]
    simp only [UInt64.toNat_toBitVec,UInt64.toNat_ofNat']
    exact quot_parts_104 (v.quot .layer2).lo.val (v.quot .layer2).hi.val 211
      (v.quot .layer2).lo.isLt (v.quot .layer2).hi.isLt (by decide)
  · change (s.getMem (word (0xfbd308 + 16 * 4))).toNat < 208 * 2 ^ 40 ∧
      (s.getMem (word (0xfbd300 + 16 * 4))).toNat + 2 ^ 64 * (s.getMem (word (0xfbd308 + 16 * 4))).toNat =
        2 ^ 104 * (v.quot .layer3).hi.val + (v.quot .layer3).lo.val
    have hl : s.getMem (word (0xfbd300 + 16 * 4)) =
        (UInt64.ofNat ((v.quot .layer3).lo.val % 2 ^ 64)).toBitVec :=
      (wire.quotLo ⟨4, by decide⟩).trans (congrArg UInt64.toBitVec
        (show (toWireABI v).quotLo ⟨4, by decide⟩ =
          UInt64.ofNat ((v.quot .layer3).lo.val % 2 ^ 64) from rfl))
    have hh : s.getMem (word (0xfbd308 + 16 * 4)) =
        (UInt64.ofNat ((v.quot .layer3).lo.val / 2 ^ 64 + (v.quot .layer3).hi.val * 2 ^ 40)).toBitVec :=
      (wire.quotHi ⟨4, by decide⟩).trans (congrArg UInt64.toBitVec
        (show (toWireABI v).quotHi ⟨4, by decide⟩ =
          UInt64.ofNat ((v.quot .layer3).lo.val / 2 ^ 64 + (v.quot .layer3).hi.val * 2 ^ 40) from rfl))
    rw [hl,hh]
    simp only [UInt64.toNat_toBitVec,UInt64.toNat_ofNat']
    exact quot_parts_104 (v.quot .layer3).lo.val (v.quot .layer3).hi.val 208
      (v.quot .layer3).lo.isLt (v.quot .layer3).hi.isLt (by decide)
theorem layer_join_words (l : Layer) (qlo qhi k : Word)
   (hqhi : qhi.toNat < layerHighBound l * 2 ^ 40) :
   let carry:=Codec.carryRad (layerSlot l)
   let cw:=word carry
   let rem:=rv64_remu k cw
   let prodLo:=qlo * cw
   let firstLo:=prodLo + rem
   let cbit : Word:=if firstLo.ult prodLo then 1 else 0
   let firstHi:=rv64_mulhu qlo cw + qhi * cw + cbit
   firstLo.toNat + 2 ^ 64 * firstHi.toNat =
     (qlo.toNat + 2 ^ 64 * qhi.toNat) * carry + k.toNat % carry ∧
   firstHi.toNat < 2 ^ 64:=by
 intro carry cw rem prodLo firstLo cbit firstHi
 have hcarry_pos : 0 < carry:=by fin_cases l <;> decide
 have hcarry_le : carry ≤ 58760:=by fin_cases l <;> decide
 have hcarry_lt : carry < 2 ^ 64:=by omega
 have hcw : cw.toNat=carry:=word_toNat hcarry_lt
 have hcw_ne : cw ≠ 0#64:=by
   intro h0
   have h1:=congrArg BitVec.toNat h0
   rw [hcw,show (0#64 : Word).toNat=0 from rfl] at h1
   omega
 have hrem_nat : rem.toNat=k.toNat % carry:=by
   dsimp only [rem,rv64_remu]
   simp only [beq_eq_false_iff_ne.mpr hcw_ne,Bool.false_eq_true,↓reduceIte,BitVec.toNat_umod,hcw]
 have hqlo_lt : qlo.toNat < 2 ^ 64:=qlo.isLt
 have hmulhu : (rv64_mulhu qlo cw).toNat=(qlo.toNat * carry) / 2 ^ 64:=by
   rw [mulhu_toNat,hcw]
 have hmulhu_lt : (rv64_mulhu qlo cw).toNat < carry:=by
   rw [hmulhu]
   exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr
     ((Nat.mul_lt_mul_of_pos_right hqlo_lt hcarry_pos).trans_eq (Nat.mul_comm _ _))
 have hqhi_mul : qhi.toNat * carry < 178 * 2 ^ 56:=by
   fin_cases l
   · change qhi.toNat * 56814 < 178 * 2 ^ 56
     have : qhi.toNat < 197 * 2 ^ 40:=hqhi; omega
   · change qhi.toNat * 58760 < 178 * 2 ^ 56
     have : qhi.toNat < 190 * 2 ^ 40:=hqhi; omega
   · change qhi.toNat * 52820 < 178 * 2 ^ 56
     have : qhi.toNat < 211 * 2 ^ 40:=hqhi; omega
   · change qhi.toNat * 53808 < 178 * 2 ^ 56
     have : qhi.toNat < 208 * 2 ^ 40:=hqhi; omega
 have hcbit_le : cbit.toNat ≤ 1:=by
   dsimp only [cbit]; split <;> decide
 have hfirstHi_nat : firstHi.toNat =
     (qlo.toNat * carry) / 2 ^ 64 + qhi.toNat * carry + cbit.toNat:=by
   dsimp only [firstHi]
   rw [BitVec.toNat_add,BitVec.toNat_add,hmulhu,BitVec.toNat_mul,hcw]
   have h1 : qhi.toNat * carry < 2 ^ 64:=by omega
   rw [Nat.mod_eq_of_lt h1]
   have h2 : (qlo.toNat * carry) / 2 ^ 64 + qhi.toNat * carry + cbit.toNat < 2 ^ 64:=by
     have : (qlo.toNat * carry) / 2 ^ 64 < carry:=by
       rw [← hmulhu]; exact hmulhu_lt
     omega
   rw [Nat.mod_eq_of_lt (by omega : (qlo.toNat * carry) / 2 ^ 64 + qhi.toNat * carry < 2 ^ 64),
       Nat.mod_eq_of_lt h2]
 have hcarry_add : firstLo.toNat + 2 ^ 64 * cbit.toNat=prodLo.toNat + rem.toNat:=by
   exact carry_bit prodLo rem
 have hprodLo : prodLo.toNat=(qlo.toNat * carry) % 2 ^ 64:=by
   dsimp only [prodLo]; rw [BitVec.toNat_mul,hcw]
 have hdivmod:=Nat.mod_add_div (qlo.toNat * carry) (2 ^ 64)
 refine ⟨?_,firstHi.isLt⟩
 rw [hfirstHi_nat,Nat.add_mul,Nat.mul_assoc]
 rw [hprodLo,hrem_nat] at hcarry_add
 omega
theorem layer_shift_gate (lo hi : Word) :
  (hi >>> (57 : Nat)).toNat < 85 ↔ lo.toNat + 2 ^ 64 * hi.toNat < 170 * 2 ^ 120:=by
 rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
 have hlo:=lo.isLt
 omega
theorem layer_cap_eq (l : Layer) : Codec.cap (layerSlot l)=170 * 2 ^ 120:=by
 fin_cases l <;> rfl
theorem below_iff_div_lt (l : Layer) (z : BitVec 256) :
  below l z ↔ low144 z / nRanks l < 98689 * Codec.carryRad (layerSlot l):=by
 unfold below
 have hpos : 0 < nRanks l:=(wots_limits l).1
 rw [Nat.div_lt_iff_lt_mul hpos]
end A156.VerifyHT
end
section
namespace A156.VerifyWalk.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.KeyExit A156.Trace
variable {s t : MachineState} {d : Draw} {i j n : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2738} {pair : Pair}
    {p : Position} {idx : Nat}
theorem finish_outside (s : MachineState) : Entry.Outside 0xfbc250 0xfbc450 s (finish s):=by
 intro a outside
 apply memEval_frame
 intro e he
 simp only [finishCode.res,List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at outside <;> revert outside <;> decide
theorem inc32 (a b : Nat) (small : a+b < 2^31) :
  BinOp.eval (.w .add) (word a) (word b)=word (a+b):=by
 apply asWord
 have A:=word_num (by omega : a<2^64)
 have B:=word_num (by omega : b<2^64)
 rw [Ranks.add32 _ _ (by rw [A,B]; exact small),A,B]
theorem frame (b : Backing s m pk sig v z) (neg : s.getReg .x29=word (2^64-1))
   (r : PairGate s (readDraw z).pos (top (readDraw z).pos) pair) :
   let p:=(readDraw z).pos
   VerifyHT.HTEntryFrame (finish s) p v 0 pair (word (cursor p (uLog p))) (word (uLog p)):=by
 let p:=(readDraw z).pos
 have eq : top p+1=uLog p:=(Nat.add_comm _ _).trans (log_eq p)
 have ht:=(final_pos (p:=p) (i:=top p) rfl).1
 have lim:=off_props p _ ht
 refine ⟨rfl,rfl,rfl,?_,rfl,r.lo,r.hi,r.first,r.lo2,r.hi2,r.second,
   rfl,rfl,?_,rfl,neg,rfl,rfl,?_,live_local b.live (finish_outside s)⟩
 · change BinOp.eval (.w .add) (s.getReg .x10) (word 120)=word (cursor p (uLog p))
   rw [r.off,inc32 (cursor p (top p) - width p (top p)) 120 (by omega),← cursor_next _ _ ht,eq]
 · change BinOp.eval (.w .add) (s.getReg .x18) (word 1)=word (uLog p)
   rw [r.slot,inc32 (top p) 1 (by have:=uLog_bounds p;omega),eq]
 · exact VerifyHT.DrawPos.of_saved_packed b.saved.even b.saved.odd b.rows.pos9
     b.rows.pos19 b.rows.f3 b.rows.last
end A156.VerifyWalk.Owner
end
section
namespace A156.VerifyWalk.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.KeyExit A156.Trace
variable {s t : MachineState} {d : Draw} {i j n : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2738} {pair : Pair}
    {p : Position} {idx : Nat}
structure Globals (s : MachineState) (p : Position) (layer val : Nat) : Prop where
 magic : s.getReg .x8=A156.KG.Chain.magic
 low : s.getReg .x14=0x1ffffffffffffff#64
 output : s.getReg .x19=word 0xfbd3f8
 stride : s.getReg .x23=8589934592#64
 radix : s.getReg .x26=word 170
 bytes : s.getReg .x27=word 24
 topPair : (s.getMem (word 0xfbc268)).toNat + 2^64*(s.getMem (word 0xfbc260)).toNat =
  2^16*val
 layers : s.getMem (word 0xfbc270)=word 0xfbd768
 stream : s.getMem (word 0xfbc278)=word 0xfbd0c0
 mask : s.getMem (word 0xfbc280)=0xffffffffffffff#64
 table : s.getMem (word 0xfbc2c8)=word (offsetU p)
 chain : s.getMem (word 0xfbc2e0)=word (256 + layer*4096)
theorem Globals.keep {l val : Nat} (g : Globals s p l val) (h : VerifyHT.HTPreserves s t) :
    Globals t p l val:=by
  refine ⟨(h.reg _ rfl).trans g.magic,(h.reg _ rfl).trans g.low,(h.reg _ rfl).trans g.output,
    (h.reg _ rfl).trans g.stride,(h.reg _ rfl).trans g.radix,(h.reg _ rfl).trans g.bytes,?_,
    (h.mem _ (by unfold VerifyHT.HTScratch;decide)).trans g.layers,(h.mem _ (by unfold VerifyHT.HTScratch;decide)).trans g.stream,
    (h.mem _ (by unfold VerifyHT.HTScratch;decide)).trans g.mask,(h.mem _ (by unfold VerifyHT.HTScratch;decide)).trans g.table,(h.mem _ (by unfold VerifyHT.HTScratch;decide)).trans g.chain⟩
  rw [h.mem _ (by unfold VerifyHT.HTScratch;decide),h.mem _ (by unfold VerifyHT.HTScratch;decide),g.topPair]
theorem shift_join (a b : Word) (val : Nat) (link : a.toNat + 2^64*b.toNat=val)
  (bd : val < 170*2^104) :
  (a <<< (16:Nat)).toNat + 2^64*((a >>> (48:Nat)) ||| (b <<< (16:Nat))).toNat =
   2^16*val:=by
 have ha:=a.isLt
 rw [BitVec.toNat_shiftLeft,BitVec.toNat_or,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
  Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
  Nat.mod_eq_of_lt (by omega : b.toNat*2^16 < 2^64),glue 16 (by omega)]
 omega
theorem globals (b : Backing s m pk sig v z) (valid : Flow.validTop v z)
  (r : Sub.PairReady s (readDraw z) 0 pair) (h : Preserves s t)
  {out : Pair} (g : PairGate t (readDraw z).pos (top (readDraw z).pos) out) :
  Globals (finish t) (readDraw z).pos 0 (joinAt v .top (carry z).val):=by
 have D:=h.safe.transfer b
 exact ⟨static_magic D.live.2,h.low.trans r.lane.low,rfl,h.stride.trans r.lane.stride,rfl,rfl,
  shift_join _ _ _ D.saved.pair valid.2.1,rfl,g.stream,g.mask,
  (h.safe (word 0xfbc2c8) (by decide)).trans r.lane.matchWord,rfl⟩
end A156.VerifyWalk.Owner
end
section
namespace A156.VerifyWalk.HTCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.KeyExit A156.Trace
open A156.VerifyWalk.Owner
variable {s t : MachineState} {d : Draw} {i j n : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2738} {pair : Pair}
    {p : Position} {l : Layer} {idx : Nat}
structure RegPair (s : MachineState) (pair : Pair) : Prop where
 a0 : s.getReg .x16 = pair.1.extractLsb' 0 64
 a1 : s.getReg .x17 = pair.1.extractLsb' 64 64
 b0 : s.getReg .x12 = pair.2.extractLsb' 0 64
 b1 : s.getReg .x11 = pair.2.extractLsb' 64 64
def SmallPair (pair : Pair):=pair.1.toNat < 2^128∧pair.2.toNat < 2^128
structure Final (s : MachineState) (pair : Pair) : Prop where
 pc : s.pc=0x3368
 fix : Pointers s
 slot : s.getReg .x24=word 36
 bit : s.getReg .x7=word 4160
 value : RegPair s pair
 small : SmallPair pair
def guards (s : MachineState):=(bits ((slots s).setPC 0x3378)).setPC 0x3388
theorem guards_steps (r : Final s pair) : Steps verifyImage s 6 6 (guards s):=by
 have a:=branch3370 (s:=slots s) rfl (c:=True) (iff_true_intro r.slot)
 rw [if_pos trivial] at a
 have b:=branch3380 (s:=bits ((slots s).setPC 0x3378)) rfl (c:=True) (iff_true_intro r.bit)
 rw [if_pos trivial] at b
 exact ((slots_steps r.pc r.fix).trans a).trans ((bits_steps rfl ⟨rfl,rfl⟩).trans b)
def outgoing (s : MachineState):=sendRoot (guards s)
theorem header (pair : Pair) (small : SmallPair pair) :
  2147496704#64=word (hdr 0 3 3 0 8 0 (Flow.hi [pair.1,pair.2])):=by
 obtain ⟨a,b⟩:=small
 have f : Flow.hi [pair.1,pair.2]=0:=by simp only [Flow.hi];omega
 rw [f]
 rfl
theorem query (r : Final s pair) : hashInput (outgoing s)=rootKey pair:=by
 apply words_request (k:=3) (l:=3) (t:=0) (i:=0) (j:=8) (n:=0)
     (xs:=[pair.1,pair.2]) (by decide) (show 2 ≤ 3 by decide) rfl rfl
 intro k hk
 interval_cases k
 · exact header pair r.small
 · rfl
 · exact r.value.a0
 · exact r.value.a1
 · exact r.value.b0
 · exact r.value.b1
 · rfl
 · rfl
theorem allowed (s : MachineState) : hashArgumentsValid (outgoing s)=true:=by
 have a : (outgoing s).getReg .x10=Terminal.src:=rfl
 have b : (outgoing s).getReg .x11=64:=rfl
 have c : (outgoing s).getReg .x12=word 0xfbc3f0:=rfl
 rw [hashArgumentsValid,a,b,c]
 decide +kernel
def incoming (s : MachineState) (a : BitVec 256):=writeHash (outgoing s) a
theorem root_walk (h : Hash) (r : Final s pair) :
  let q:=rootKey pair
  Walk verifyImage h s (incoming s (h q)) [(q,h q)] 24 153 1:=by
 obtain ⟨p,ec⟩:=sendRoot_steps (s:=guards s) rfl ⟨rfl,rfl⟩
 exact (Walk.ordinary ((guards_steps r).trans p)).trans (.hash ec rfl (allowed s) (query r))
end A156.VerifyWalk.HTCaller
end
section
namespace A156.VerifyWalk.HTCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.KeyExit A156.Trace
open A156.VerifyWalk.Owner
variable {s t : MachineState} {d : Draw} {i j n : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2738} {pair : Pair}
    {p : Position} {l : Layer} {idx : Nat}
theorem to_leave (h : Hash) (r : Final s pair) (key : Data.Stored s 32 pk) :
   let q:=rootKey pair
   let a:=h q
   ∃ t,Walk verifyImage h s t [(q,a)] (24+compareSteps a pk) (153+compareSteps a pk) 1 ∧
     t.pc=0x1070∧t.getReg .x2=word 0xfbc250∧t.getReg .x10=status a pk:=by
 let a:=h (rootKey pair)
 have ⟨lo,hi,_⟩:=writeHash_getMem_words (outgoing s) a
 have key' : Data.Stored (incoming s a) 32 pk := by
   intro k hk
   have k' : k<2 := by omega
   interval_cases k
   · exact key 0 (by decide)
   · exact key 1 (by decide)
 obtain ⟨t,c,pc,sp,val⟩ := compare_key (a:=a) rfl rfl key' lo hi
 exact ⟨_,(root_walk h r).trans (.ordinary c),pc,sp,val⟩
theorem exit_status (hval : s.getReg .x10=status z pk) :
   answer s=Port.verdict (pkOf z == pk):=by
 rw [answer,hval,status]
 by_cases equal : pkOf z=pk
 · rw [if_pos equal,equal,beq_self_eq_true]
   rfl
 · rw [if_neg equal,beq_eq_false_iff_ne.mpr equal]
   rfl
theorem final_settles (h : Hash) (r : Final s pair) (key : Data.Stored s 32 pk) :
  let q:=rootKey pair
  Settles h s ([(q,h q)],Port.verdict (pkOf (h q) == pk)):=by
 obtain ⟨t,walk,pc,sp,status'⟩:=to_leave h r key
 dsimp only
 rw [← exit_status status']
 exact exit_walk walk pc sp
end A156.VerifyWalk.HTCaller
end
section
namespace A156.VerifyWalk.HTCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.KeyExit A156.Trace
open A156.VerifyWalk.Owner
variable {s t : MachineState} {d : Draw} {i j n : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2738} {pair : Pair}
    {p : Position} {l : Layer} {idx : Nat}
attribute [local irreducible] A156.Trace.play Frozen.HT.climb
def endSlot (p : Position) (l : Layer):=Frozen.HT.laySlot p l + Frozen.HT.width p l
theorem slot_limits (p : Position) (l : Layer) : endSlot p l ≤ 36:=by
 rw [endSlot,Frozen.HT.slot_eq,Frozen.HT.width_eq]
 exact ((Frozen.HT.slot_geometry (f1 p) (f3 p)).2.2.2.2.2 l).1
theorem cursor_last (p : Position) :
  endSlot p 3=36∧cursor p (endSlot p 3)=4160:=by
 have e : endSlot p 3=36:=by
  rw [endSlot,Frozen.HT.slot_eq,Frozen.HT.width_eq]
  exact (Frozen.HT.slot_geometry (f1 p) (f3 p)).2.2.2.2.1
 rw [e]
 exact ⟨rfl,(Route156.shape (f1 p) (f3 p)).2.1⟩
theorem climb_small (h : Hash) (p : Position) (v : Codec.CodecValue) (l : Layer)
  (n j k i : Nat) (x : Node) (hx : x.toNat < 2^128) :
  (play h (Frozen.HT.climb p v l n j k i x)).2.toNat < 2^128:=by
 induction n generalizing j k i x with
 | zero=>rw [Frozen.HT.climb,play];exact hx
 | succ n ih =>
  rw [Frozen.HT.climb,play]
  exact ih _ _ _ _ (Owner.small _)
theorem top_small (val : Nat) (bd : val < Codec.cap .top) (x : Node) :
  (Frozen.HT.topJoin val x).toNat < 2^128:=by
 rw [Frozen.HT.topJoin,BitVec.toNat_ofNat]
 change val < 170*2^104 at bd
 exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
theorem last_small (p : Position) (v : Codec.CodecValue) (l : Layer)
   (val : Nat) (bd : val < Codec.cap .top) (x : Node) (hx : x.toNat < 2^128) :
   SmallPair (Frozen.HT.lastPair p v l val x):=by
 have u : (if l=3 then Frozen.HT.topJoin val x else
     sibAt p v (Frozen.HT.laySlot p l + (Frozen.HT.pathLen p l-2)) x).toNat < 2^128:=by
   split
   · exact top_small _ bd _
   · rename_i h
     have b:=slot_limits p l
     rw [endSlot,Frozen.HT.width,if_neg h] at b
     have len : 2 ≤ Frozen.HT.pathLen p l:=by
       rw [Frozen.HT.height_eq]
       exact (show ∀ s t : Route156.Flag,∀ k : Layer,2 ≤ Frozen.HT.len s t k by decide +kernel) _ _ _
     exact sibling_small _ _ _ (by omega) _
 dsimp only [Frozen.HT.lastPair,orient,SmallPair]
 split <;> first | exact ⟨hx,u⟩ | exact ⟨u,hx⟩
theorem recovered_small (h : Hash) (p : Position) (v : Codec.CodecValue) (l : Layer)
  (ds : List Nat) (first : Node) (val : Nat) (bd : val < Codec.cap .top) :
  SmallPair (play h (Frozen.recover p v l ds first val)).2:=by
 rw [Frozen.recover,play_link]
 dsimp only
 rw [Frozen.HT.path,play,play_link]
 dsimp only
 rw [play]
 exact last_small _ _ _ _ bd _ (climb_small _ _ _ _ _ _ _ _ _ (Owner.small _))
end A156.VerifyWalk.HTCaller
end
section
namespace A156.VerifyWalk.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.KeyExit A156.Trace
variable {s t : MachineState} {d : Draw} {i j n : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2738} {pair : Pair}
    {p : Position} {idx : Nat}
attribute [local irreducible] A156.Trace.play A156.Fts.ftsClimb
structure ReadyHT (s : MachineState) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2738) (v : Codec.CodecValue) (z : BitVec 256) (pair : Pair) : Prop where
 entry : VerifyHT.HTEntryFrame s (readDraw z).pos v 0 pair
  (word (cursor (readDraw z).pos (uLog (readDraw z).pos))) (word (uLog (readDraw z).pos))
 kept : Entry.Kept s m pk sig
 saved : Globals s (readDraw z).pos 0 (joinAt v .top (carry z).val)
theorem whole (oracle : Hash) (b : Backing s m pk sig v z) (valid : Flow.validTop v z)
   (r : Sub.PairReady s (readDraw z) 0 pair) :
   let d:=readDraw z
   let job:=play oracle (Sub.climb d v pair)
   ∃ t,Walk verifyImage oracle s t job.1 (ownerSteps d + 31) (ownerCost d + 31) (uLog d.pos) ∧
     ReadyHT t m pk sig v z job.2:=by
 obtain ⟨u,path,w,g,e⟩:=entire oracle b r
 have D:=w.safe.transfer b
 have donePath:=path.trans (.ordinary (finish_steps e.pc e.fix))
 rw [List.append_nil,Nat.add_zero] at donePath
 exact ⟨_,donePath,frame D g e,D.kept.keep (finish_outside u) (by decide) (by decide),
   globals b valid r w e⟩
def htReply (pk : PublicKey) (v : Codec.CodecValue) (h : Hash) (z : BitVec 256) (p : Pair) : Reply :=
 let job:=play h (Terminal.topPath pk v (readDraw z) (joinAt v .top (carry z).val) p)
 (job.1,Port.verdict job.2)
def AfterFTS : Prop :=
 ∀ m pk sig v,Codec.decode sig=some v→ ∀ (h : Hash) z,h (digestQuery m v)=z→
  Flow.validTop v z→ ∀ s pair,ReadyHT s m pk sig v z pair→
   Settles h s (htReply pk v h z pair)
theorem split_owner (pk : PublicKey) (v : Codec.CodecValue) (h : Hash) (z : BitVec 256) (pair : Pair) :
  let job:=play h (Sub.climb (readDraw z) v pair)
  Sub.ownerReply pk v h z pair=prepend job.1 (htReply pk v h z job.2):=by
 simp only [Sub.ownerReply,htReply,play_link]
 rfl
theorem after_fts (post : AfterFTS) : Sub.AfterRoot:=by
 intro m pk sig v dec h z same valid s pair b r
 obtain ⟨t,path,ready⟩:=whole h b valid r
 rw [split_owner]
 exact before_walk path (post m pk sig v dec h z same valid t _ ready)
theorem verified_fts (post : AfterFTS) : Assembly.VerifySimulation :=
 Sub.verified_root (after_fts post)
theorem cost_fts (post : AfterFTS) :
  (Assembly.candidate scanImage).VerificationCycles 547600 ∧
  (Assembly.candidate scanImage).VerificationCompressionLimit :=
 Sub.cost_root (after_fts post)
end A156.VerifyWalk.Owner
end
section
namespace A156.VerifyWalk.HTCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.KeyExit A156.Trace
open A156.VerifyWalk.Owner
variable {s t : MachineState} {d : Draw} {i j n : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2738} {pair : Pair}
    {p : Position} {l : Layer} {idx : Nat}
open A156.VerifyHT
structure Enter (s : MachineState) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2738) (v : Codec.CodecValue) (p : Position) (l : Layer) (val : Nat)
  (pair : Pair) : Prop where
 entry : HTEntryFrame s p v l pair (word (cursor p (Frozen.HT.laySlot p l)))
  (word (Frozen.HT.laySlot p l))
 kept : Entry.Kept s m pk sig
 saved : Globals s p l.val val
structure Call (s : MachineState) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2738) (v : Codec.CodecValue) (p : Position) (l : Layer) (val : Nat)
  (z : BitVec 256) : Prop where
 frame : HTRecoverEntry s p v l z (word (cursor p (Frozen.HT.laySlot p l)))
  (word (Frozen.HT.laySlot p l))
 kept : Entry.Kept s m pk sig
 saved : Globals s p l.val val
 ptr : s.getReg .x13=word 0xfbd360
 stride : s.getReg .x20=word 48
 ones : s.getReg .x29=word (2^64-1)
structure Return (s : MachineState) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2738) (v : Codec.CodecValue) (p : Position) (l : Layer) (val : Nat)
  (pair : Pair) : Prop where
 pc : s.pc=0x3350
 fix : Pointers s
 value : RegPair s pair
 draw : DrawPos s p
 live : WithData v s
 kept : Entry.Kept s m pk sig
 saved : Globals s p l.val val
 drawPtr : s.getReg .x6=word 0xfbc310
 bit : s.getReg .x7=word (cursor p (endSlot p l))
 stride : s.getReg .x20=word 48
 layers : s.getReg .x22=word 0xfbd768
 slot : s.getReg .x24=word (endSlot p l)
 number : s.getReg .x28=word (l.val+1)
 ones : s.getReg .x29=word (2^64-1)
 one : s.getReg .x31=word 1
 limit : s.getMem (word 0xfbc2c0)=word 98689
variable {val : Nat}
theorem first (a : ReadyHT s m pk sig v z pair) :
  Enter s m pk sig v (readDraw z).pos 0 (joinAt v .top (carry z).val) pair :=
 ⟨a.entry,a.kept,a.saved⟩
theorem call_of_gate (a : Enter s m pk sig v p l val pair)
  (f : HTRecoverEntry t p v l z (word (cursor p (Frozen.HT.laySlot p l)))
   (word (Frozen.HT.laySlot p l))) (g : HTPreserves s t) :
  Call t m pk sig v p l val z :=
 ⟨f,g.kept a.kept,a.saved.keep g,(g.reg _ rfl).trans a.entry.qBase,
  (g.reg _ rfl).trans a.entry.stride,(g.reg _ rfl).trans a.entry.negOne⟩
def RecoverJob (v : Codec.CodecValue) (p : Position) (l : Layer) (val : Nat) (z : BitVec 256) :=
 Frozen.recover p v l (unrank l (rank l z))
  (BitVec.ofNat 129 (joinAt v (layerSlot l) (grant l z))) val
def RecoverCorrect : Prop :=
 ∀ (h : Hash) (s : MachineState) m pk sig v p l val z,
  val < Codec.cap .top→ validLayer v l z→ Call s m pk sig v p l val z→
  let job:=play h (RecoverJob v p l val z)
  ∃ t n c b,Walk verifyImage h s t job.1 n c b∧Return t m pk sig v p l val job.2
def GateCorrect : Prop :=
 ∀ (h : Hash) (s : MachineState) p v l pair bit slot,
  HTEntryFrame s p v l pair bit slot→
  let q:=wotsKey p l pair
  let z:=h q
  (validLayer v l z→ ∃ t n c,Walk verifyImage h s t [(q,z)] n c 1 ∧
   HTRecoverEntry t p v l z bit slot∧HTPreserves s t) ∧
  (¬ validLayer v l z→ Settles h s ([(q,z)],none))
end A156.VerifyWalk.HTCaller
end
section
namespace A156.VerifyWalk.HTCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.KeyExit A156.Trace
open A156.VerifyWalk.Owner
variable {s t : MachineState} {d : Draw} {i j n : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2738} {pair : Pair}
    {p : Position} {l : Layer} {idx : Nat}
open A156.VerifyHT
variable {val : Nat}
def LeafWords (s : MachineState) (x : Node) : Prop :=
 ∃ a : BitVec 256,
  s.getMem (word 0xfbd5f8) = a.extractLsb' 0 64 ∧
  s.getMem (word 0xfbd600) = a.extractLsb' 64 64 ∧
  s.getMem (word 0xfbd608) = a.extractLsb' 128 64 ∧
  project 120 a=x
structure LeafExit (s : MachineState) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2738) (v : Codec.CodecValue) (p : Position) (l : Layer) (val : Nat)
  (z : BitVec 256) (x : Node) : Prop where
 pc : s.pc=0x2f58
 sp : s.getReg .x2=word 0xfbc250
 ptr : s.getReg .x13=word 0xfbd360
 leafPtr : s.getReg .x15=word (0xfbc310 + 4*l.val)
 tag : s.getReg .x17=word (4096*l.val)
 stride : s.getReg .x20=word 48
 ones : s.getReg .x29=word (2^64-1)
 slot_l1 : s.getMem (word 0xfbc288)=word (l.val+1)
 first_hi : s.getMem (word 0xfbc290)=word (joinAt v (layerSlot l) (grant l z) / 2^64)
 first_lo : s.getMem (word 0xfbc298)=word (joinAt v (layerSlot l) (grant l z) % 2^64)
 saved_slot : s.getMem (word 0xfbc2a0)=word (Frozen.HT.laySlot p l)
 saved_bit : s.getMem (word 0xfbc2a8)=word (cursor p (Frozen.HT.laySlot p l))
 saved_layerPtr : s.getMem (word 0xfbc2d0)=word (0xfbd768 + 48*l.val)
 saved_layer : s.getMem (word 0xfbc2d8)=word l.val
 saved_treePtr : s.getMem (word 0xfbc2f0)=word (0xfbc348 + 8*l.val)
 kLimit : s.getMem (word 0xfbc2c0)=word 98689
 draw : DrawPos s p
 data : WithData v s
 kept : Entry.Kept s m pk sig
 saved : Globals s p l.val val
 node : LeafWords s x
def WotsCorrect : Prop :=
 ∀ (h : Hash) (s : MachineState) m pk sig v p l val z,
  val < Codec.cap .top→ validLayer v l z→ Call s m pk sig v p l val z→
  let job:=play h (Frozen.HT.leaf p v l (unrank l (rank l z)))
  ∃ t n c b,Walk verifyImage h s t job.1 n c b∧LeafExit t m pk sig v p l val z job.2
def PathCorrect : Prop :=
 ∀ (h : Hash) (s : MachineState) m pk sig v p l val z x,
  val < Codec.cap .top→ validLayer v l z→ LeafExit s m pk sig v p l val z x→
  let job:=play h (Frozen.HT.path p v l (BitVec.ofNat 129 (joinAt v (layerSlot l) (grant l z))) val x)
  ∃ t n c b,Walk verifyImage h s t job.1 n c b∧Return t m pk sig v p l val job.2
theorem recovered (leaf : WotsCorrect) (path : PathCorrect) : RecoverCorrect:=by
 intro h s m pk sig v p l val z bd valid a
 obtain ⟨t,n,c,b,w,r⟩:=leaf h s m pk sig v p l val z bd valid a
 obtain ⟨u,k,d,f,q,e⟩:=path h t m pk sig v p l val z _ bd valid r
 dsimp only
 rw [RecoverJob,Frozen.recover,play_link]
 exact ⟨u,n+k,c+d,b+f,w.trans q,e⟩
end A156.VerifyWalk.HTCaller
end
section
namespace A156.VerifyHT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon A156.Paid A156.Trace
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Cached A156.KeyExit
open A156.VerifyWalk A156.LinkedDecode A156.Flow
def htGateSlice : List (BitVec 32):=[
 0x04713c23#32,0x000e0393#32,0x002e1513#32,0x00a30533#32,0x08a13c23#32,0x00056503#32,0x008e1793#32,0x00c51513#32,
 0x003e1293#32,0x0c010313#32,0x00530333#32,0x03833283#32,0x00f50533#32,0x00450513#32,0x08a6bc23#32,0x0a56b023#32,
 0x0b06b423#32,0x0b16b823#32,0x0ac6bc23#32,0x0cb6b023#32,0x0c06b423#32,0x0c06b823#32,0x00001537#32,0x1a85051b#32,
 0x00a10533#32,0x04000593#32,0x1a010613#32,0x00000293#32,0x00000073#32,0x09c13423#32,0x034e0533#32,0x00ab0b33#32,
 0x008b2583#32,0x00000613#32,0x03830513#32,0x0aa13023#32,0x09613023#32,0x028b3803#32,0x0015851b#32,0x02051793#32,
 0x01c7d793#32,0x00f808b3#32,0x1b015283#32,0x0008b783#32,0x1a813303#32,0x0088b883#32,0x01f29393#32,0x1a013283#32,
 0x01f31e13#32,0x02135313#32,0x0063eb33#32,0x0212d313#32,0x006e6e33#32,0x02000313#32,0x0380006f#32,0x011f33b3#32,
 0x0013c393#32,0x407004b3#32,0x0114f933#32,0x00f4f4b3#32,0x009e3ab3#32,0x412f0f33#32,0x415f0b33#32,0x409e0e33#32,
 0x00161613#32,0xfff30313#32,0x00766633#32,0x03d30663#32,0x03fe5393#32,0x001b1b13#32,0x007b6f33#32,0x001e1e13#32,
 0x0062d3b3#32,0x0013f393#32,0x007e6e33#32,0xfb1f18e3#32,0x00fe33b3#32,0xfadff06f#32,0x08013f03#32,0x00cf6783#32,
 0x07013883#32,0x031788b3#32,0x3d1676e3#32,0x08813883#32,0x00188393#32,0x00439893#32,0x20010293#32,0x011288b3#32,
 0x7ff88893#32,0x6b188293#32,0x6b18b883#32,0x0082b283#32,0x02f8b333#32,0x02f282b3#32,0x005302b3#32,0x02f888b3#32,
 0x02f67633#32,0x00c884b3#32,0x0114b633#32,0x00c282b3#32,0x0392d613#32,0x05500793#32,0x38f676e3#32,0x04513023#32,
 0x00200613#32,0x06c56063#32,0x00000893#32,0x00050793#32,0x0100006f#32,0x00060893#32,0x40c782bb#32,0x045ff663#32,
 0x01178633#32,0x0016561b#32,0x00461293#32,0x005802b3#32,0x0082b303#32,0x01630863#32,0x006b32b3#32,0xfc028ce3#32,
 0x0100006f#32,0x0002b283#32,0x005e32b3#32,0xfc0284e3#32,0x00060793#32,0x00088613#32,0x411782bb#32,0xfc5fe2e3#32,
 0x0080006f#32,0x00000613#32,0x04913423#32,0x02713c23#32,0x05813823#32,0x004f6c03#32,0x001c5893#32,0x40c584bb#32,
 0x020f3a83#32,0x02a885b3#32,0x009585b3#32,0x02059593#32,0x01d5d593#32,0x00ba85b3#32,0x0005b783#32,0x2e078ce3#32,
 0x01600593#32,0x06b13423#32,0x00000093#32,0x00461593#32,0x00b805b3#32,0x0085b803#32,0x0005b283#32,0x001c059b#32,
 0x0015d91b#32,0x410b0833#32,0x005e3333#32,0x40680833#32,0x405e02b3#32,0x03f00313#32,0x00181813#32,0x0062d3b3#32,
 0x0013f393#32,0x0103e833#32,0x00f833b3#32,0x0013ce13#32,0xfff38393#32,0x00f3f3b3#32,0x40780833#32,0x00109093#32,
 0xfff30313#32,0x01c0e0b3#32,0xfdd318e3#32,0x00200793#32,0x0aa10f93#32,0x07213023#32,0x08f5e863#32,0x000f6e03#32,
 0x0aa10f13#32,0x00090b13#32,0xfffb0b1b#32,0x040e0e63#32,0x00000393#32,0x00000793#32,0x02ab05b3#32,0x02059593#32,
 0x01d5d593#32,0x00ba82b3#32,0x02061593#32,0x0205dc93#32,0x00060313#32,0x02031593#32,0x01d5d593#32,0x00b285b3#32,
 0x0005b903#32,0x0320e463#32,0x00038593#32,0x412080b3#32,0x00138393#32,0x0017879b#32,0x01c3fa63#32,0xfff30313#32,
 0xfd95eae3#32,0x0080006f#32,0x00000793#32,0x000e059b#32,0x20b78ae3#32,0x20f668e3#32,0x00ff0023#32,0x001f0f13#32,
 0x40f6063b#32,0xf80b12e3#32,0x1e061ee3#32,0x1e009ce3#32,0x08013f03#32,0x000f6083#32,0x06013c83#32,0x019f8cb3#32,
 0xfff8889b#32,0x04008e63#32,0x00000593#32,0x00000793#32,0x02a88633#32,0x02061613#32,0x01d65613#32,0x00ca82b3#32,
 0x02049613#32,0x02065313#32,0x00048613#32,0x02061393#32,0x01d3d393#32,0x007283b3#32,0x0003be03#32,0x03c86463#32,
 0x00058393#32,0x41c80833#32,0x00158593#32,0x0017879b#32,0x0015fa63#32,0xfff60613#32,0xfc63eae3#32,0x0080006f#32,
 0x00000793#32,0x0000859b#32,0x16b78ee3#32,0x16f4ece3#32,0x00fc8023#32,0x001c8c93#32,0x40f484bb#32,0xf80892e3#32,
 0x160492e3#32,0x160810e3#32,0xff9c051b#32,0xffac0593#32,0x02051613#32,0x02065313#32,0x0015dc9b#32,0x00030593#32,
 0x00bf8633#32,0x00064603#32,0x01967663#32,0x00158593#32,0xff85e8e3#32,0x06c0106f#32
]
def htExitSlice : List (BitVec 32):=[
 0x08813503#32,0x00251513#32,0x0145051b#32,0xc09fd06f#32,0x08813503#32,0x00251513#32,0x0155051b#32,0xbf9fd06f#32,
 0x01600513#32,0x0080006f#32,0x01700513#32,0x06a13423#32,0x08813503#32,0x00251513#32,0x06813583#32,0x00b5053b#32,
 0xbd5fd06f#32
]
theorem htGateSlice_length : htGateSlice.length=262:=rfl
theorem htExitSlice_length : htExitSlice.length=17:=rfl
theorem verifyImage_htGateSlice : (verifyImage.code.drop 1490).take 262=htGateSlice:=by
 decide +kernel
theorem verifyImage_htExitSlice : (verifyImage.code.drop 2327).take 17=htExitSlice:=by
 decide +kernel
attribute [local irreducible] verifyImage
theorem verifyImage_code_htGate (off : Nat) (hoff : off < 262) :
  verifyImage.code[1490 + off]? = htGateSlice[off]? := by
 have h1 : verifyImage.code[1490 + off]? = (verifyImage.code.drop 1490)[off]? := by
  rw [List.getElem?_drop]
 have hpref : htGateSlice <+: verifyImage.code.drop 1490:=by
  rw [← verifyImage_htGateSlice]
  exact List.take_prefix 262 _
 obtain ⟨rest,hrest⟩:=hpref
 rw [h1,← hrest,List.getElem?_append_left (by rw [htGateSlice_length]; omega)]
theorem verifyImage_code_htExit (off : Nat) (hoff : off < 17) :
  verifyImage.code[2327 + off]? = htExitSlice[off]? := by
 have h1 : verifyImage.code[2327 + off]? = (verifyImage.code.drop 2327)[off]? := by
  rw [List.getElem?_drop]
 have hpref : htExitSlice <+: verifyImage.code.drop 2327:=by
  rw [← verifyImage_htExitSlice]
  exact List.take_prefix 17 _
 obtain ⟨rest,hrest⟩:=hpref
 rw [h1,← hrest,List.getElem?_append_left (by rw [htExitSlice_length]; omega)]
theorem fetch_htGate {s : MachineState} {off : Nat} {w : BitVec 32} {i : Instruction}
    (hoff : off < 262) (hpc : s.pc=word (0x2748 + 4 * off))
    (hw : htGateSlice[off]? = some w) (hdec : decodeInstruction w=some i) :
    Riscv.fetch verifyImage s=some i:=by
  have hp : s.pc.toNat=0x2748 + 4 * off:=by rw [hpc]; exact word_toNat (by omega)
  have hidx : (s.pc.toNat - 0x1000) / 4=1490 + off:=by omega
  unfold Riscv.fetch
  rw [if_pos ⟨by omega,by omega⟩,hidx,verifyImage_code_htGate off hoff,hw]
  simpa using hdec
theorem step_htGate {s t : MachineState} {off : Nat} {w : BitVec 32} {m : Micro} {c : Nat}
    (hoff : off < 262) (hpc : s.pc=word (0x2748 + 4 * off))
    (hw : htGateSlice[off]? = some w)
    (hcls : (decodeInstruction w).bind (fun i=>(classify i).map (fun m=>(m,instructionCycles i)))=some (m,c))
    (hm : m.exec s=some t) :
    Steps verifyImage s 1 c t:=by
  have hpc_nat : (word (0x2748 + 4 * off)).toNat=0x2748 + 4 * off:=word_toNat (by omega)
  apply step_word hpc (by rw [hpc_nat]; omega) (by rw [hpc_nat]; omega) _ hcls hm
  have hidx : ((word (0x2748 + 4 * off)).toNat - 0x1000) / 4=1490 + off:=by rw [hpc_nat]; omega
  rw [hidx,verifyImage_code_htGate off hoff,hw]
theorem step_htExit {s t : MachineState} {off : Nat} {w : BitVec 32} {m : Micro} {c : Nat}
    (hoff : off < 17) (hpc : s.pc=word (0x345c + 4 * off))
    (hw : htExitSlice[off]? = some w)
    (hcls : (decodeInstruction w).bind (fun i=>(classify i).map (fun m=>(m,instructionCycles i)))=some (m,c))
    (hm : m.exec s=some t) :
    Steps verifyImage s 1 c t:=by
  have hpc_nat : (word (0x345c + 4 * off)).toNat=0x345c + 4 * off:=word_toNat (by omega)
  apply step_word hpc (by rw [hpc_nat]; omega) (by rw [hpc_nat]; omega) _ hcls hm
  have hidx : ((word (0x345c + 4 * off)).toNat - 0x1000) / 4=2327 + off:=by rw [hpc_nat]; omega
  rw [hidx,verifyImage_code_htExit off hoff,hw]
theorem getMem_setReg_eq (s : MachineState) (r : Reg) (v a : Word) :
  (s.setReg r v).getMem a=s.getMem a:=by
 unfold MachineState.setReg
 split <;> rfl
private theorem exit_code_ne_zero (base : Nat) (hb1 : 1 ≤ base) (hb2 : base ≤ 30) (l : Layer) :
  word (base + 4 * l.val) ≠ 0#64:=by
 intro h
 have h1:=congrArg BitVec.toNat h
 rw [word_toNat (by omega),show (0#64 : Word).toNat=0 from rfl] at h1
 omega
theorem pc_setPC (s : MachineState) (a : Word) : (s.setPC a).pc=a:=rfl
private theorem addw_exit_code (l : Layer) (imm : Nat) (himm : imm < 32) :
  BitVec.signExtend 64 (BitVec.truncate 32 (word l.val <<< (2 : Nat)) + BitVec.truncate 32 (word imm)) =
   word (imm + 4 * l.val):=by
 fin_cases l <;> (interval_cases imm <;> decide)
theorem exit_stub_20 {s : MachineState} {l : Layer}
    (hpc : s.pc=0x345c) (hsp : s.getReg .x2=word 0xfbc250)
    (hl : s.getMem (word 0xfbc2d8)=word l.val) :
    ∃ t,Steps verifyImage s 4 4 t ∧
      t.pc=0x1070∧t.getReg .x2=word 0xfbc250 ∧
      t.getReg .x10=word (20 + 4 * l.val)∧t.getReg .x10 ≠ 0#64:=by
  have h0 : Steps verifyImage s 1 1 ((s.setReg .x10 (word l.val)).setPC 0x3460):=by
    refine step_htExit (off:=0) (m := .load .d .x10 .x2 136#64) (c:=1) (by decide) hpc rfl rfl ?_
    simp only [Micro.exec,hsp,LoadKind.read,LoadKind.width,hpc,
      show word 0xfbc250 + 136#64=word 0xfbc2d8 from rfl,
      show accessValid (word 0xfbc2d8) 8=true by decide,↓reduceIte,hl]
    rfl
  set s1:=(s.setReg .x10 (word l.val)).setPC 0x3460
  have h1 : Steps verifyImage s1 1 1 ((s1.setReg .x10 (word l.val <<< (2 : Nat))).setPC 0x3464):=by
    refine step_htExit (off:=1) (m := .alu .x10 .sll (.reg .x10) (.imm 2#64)) (c:=1) (by decide) rfl rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,s1,pc_setPC,getReg_setPC,getReg_setReg_ite,
      reduceCtorEq,↓reduceIte]
    rfl
  set s2:=(s1.setReg .x10 (word l.val <<< (2 : Nat))).setPC 0x3464
  have h2 : Steps verifyImage s2 1 1 ((s2.setReg .x10 (word (20 + 4 * l.val))).setPC 0x3468):=by
    refine step_htExit (off:=2) (m := .alu .x10 (.w .add) (.reg .x10) (.imm 20#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have ha:=addw_exit_code l 20 (by decide)
    simp only [Micro.exec,BinOp.eval,wordResult,Src.eval,s2,pc_setPC,getReg_setPC,
      getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    change some ((s2.setReg .x10 _).setPC _)=_
    rw [show (20#64 : Word)=word 20 from rfl,ha]; rfl
  set s3:=(s2.setReg .x10 (word (20 + 4 * l.val))).setPC 0x3468
  have h3 : Steps verifyImage s3 1 1 ((s3.setReg .x0 0x346c).setPC 0x1070):=by
    refine step_htExit (off:=3) (m := .jal .x0 (0x1070#64 - 0x3468#64)) (c:=1) (by decide) rfl rfl rfl ?_
    simp only [Micro.exec,s3,pc_setPC]; rfl
  set t:=(s3.setReg .x0 0x346c).setPC 0x1070
  refine ⟨t,((h0.trans h1).trans h2).trans h3,rfl,?_,?_,?_⟩
  · simp [t,s3,s2,s1,getReg_setReg_ite,hsp]
  · simp [t,s3,getReg_setReg_ite]
  · simp only [t,s3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    exact exit_code_ne_zero 20 (by decide) (by decide) l
theorem exit_stub_21 {s : MachineState} {l : Layer}
    (hpc : s.pc=0x346c) (hsp : s.getReg .x2=word 0xfbc250)
    (hl : s.getMem (word 0xfbc2d8)=word l.val) :
    ∃ t,Steps verifyImage s 4 4 t ∧
      t.pc=0x1070∧t.getReg .x2=word 0xfbc250 ∧
      t.getReg .x10=word (21 + 4 * l.val)∧t.getReg .x10 ≠ 0#64:=by
  have h0 : Steps verifyImage s 1 1 ((s.setReg .x10 (word l.val)).setPC 0x3470):=by
    refine step_htExit (off:=4) (m := .load .d .x10 .x2 136#64) (c:=1) (by decide) hpc rfl rfl ?_
    simp only [Micro.exec,hsp,LoadKind.read,LoadKind.width,hpc,
      show word 0xfbc250 + 136#64=word 0xfbc2d8 from rfl,
      show accessValid (word 0xfbc2d8) 8=true by decide,↓reduceIte,hl]
    rfl
  set s1:=(s.setReg .x10 (word l.val)).setPC 0x3470
  have h1 : Steps verifyImage s1 1 1 ((s1.setReg .x10 (word l.val <<< (2 : Nat))).setPC 0x3474):=by
    refine step_htExit (off:=5) (m := .alu .x10 .sll (.reg .x10) (.imm 2#64)) (c:=1) (by decide) rfl rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,s1,pc_setPC,getReg_setPC,getReg_setReg_ite,
      reduceCtorEq,↓reduceIte]
    rfl
  set s2:=(s1.setReg .x10 (word l.val <<< (2 : Nat))).setPC 0x3474
  have h2 : Steps verifyImage s2 1 1 ((s2.setReg .x10 (word (21 + 4 * l.val))).setPC 0x3478):=by
    refine step_htExit (off:=6) (m := .alu .x10 (.w .add) (.reg .x10) (.imm 21#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have ha:=addw_exit_code l 21 (by decide)
    simp only [Micro.exec,BinOp.eval,wordResult,Src.eval,s2,pc_setPC,getReg_setPC,
      getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    change some ((s2.setReg .x10 _).setPC _)=_
    rw [show (21#64 : Word)=word 21 from rfl,ha]; rfl
  set s3:=(s2.setReg .x10 (word (21 + 4 * l.val))).setPC 0x3478
  have h3 : Steps verifyImage s3 1 1 ((s3.setReg .x0 0x347c).setPC 0x1070):=by
    refine step_htExit (off:=7) (m := .jal .x0 (0x1070#64 - 0x3478#64)) (c:=1) (by decide) rfl rfl rfl ?_
    simp only [Micro.exec,s3,pc_setPC]; rfl
  set t:=(s3.setReg .x0 0x347c).setPC 0x1070
  refine ⟨t,((h0.trans h1).trans h2).trans h3,rfl,?_,?_,?_⟩
  · simp [t,s3,s2,s1,getReg_setReg_ite,hsp]
  · simp [t,s3,getReg_setReg_ite]
  · simp only [t,s3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    exact exit_code_ne_zero 21 (by decide) (by decide) l
theorem exit_stub_tail {s : MachineState} {l : Layer} {base : Nat}
    (hb1 : 1 ≤ base) (hb2 : base ≤ 30)
    (hpc : s.pc=0x348c) (hsp : s.getReg .x2=word 0xfbc250)
    (hl : s.getMem (word 0xfbc2d8)=word l.val)
    (hbase : s.getMem (word 0xfbc2b8)=word base) :
    ∃ t,Steps verifyImage s 5 5 t ∧
      t.pc=0x1070∧t.getReg .x2=word 0xfbc250 ∧
      t.getReg .x10=word (base + 4 * l.val)∧t.getReg .x10 ≠ 0#64:=by
  have h0 : Steps verifyImage s 1 1 ((s.setReg .x10 (word l.val)).setPC 0x3490):=by
    refine step_htExit (off:=12) (m := .load .d .x10 .x2 136#64) (c:=1) (by decide) hpc rfl rfl ?_
    simp only [Micro.exec,hsp,LoadKind.read,LoadKind.width,hpc,
      show word 0xfbc250 + 136#64=word 0xfbc2d8 from rfl,
      show accessValid (word 0xfbc2d8) 8=true by decide,↓reduceIte,hl]
    rfl
  set s1:=(s.setReg .x10 (word l.val)).setPC 0x3490
  have h1 : Steps verifyImage s1 1 1 ((s1.setReg .x10 (word l.val <<< (2 : Nat))).setPC 0x3494):=by
    refine step_htExit (off:=13) (m := .alu .x10 .sll (.reg .x10) (.imm 2#64)) (c:=1) (by decide) rfl rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,s1,pc_setPC,getReg_setPC,getReg_setReg_ite,
      reduceCtorEq,↓reduceIte]
    rfl
  set s2:=(s1.setReg .x10 (word l.val <<< (2 : Nat))).setPC 0x3494
  have h2 : Steps verifyImage s2 1 1 ((s2.setReg .x11 (word base)).setPC 0x3498):=by
    refine step_htExit (off:=14) (m := .load .d .x11 .x2 104#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hsp2 : s2.getReg .x2=word 0xfbc250:=by simp [s2,s1,getReg_setReg_ite,hsp]
    have hb2' : s2.getMem (word 0xfbc2b8) = word base := by
      simp only [s2,s1,MachineState.getMem_setPC,getMem_setReg_eq,hbase]
    simp only [Micro.exec,hsp2,LoadKind.read,LoadKind.width,
      show word 0xfbc250 + 104#64=word 0xfbc2b8 from rfl,
      show accessValid (word 0xfbc2b8) 8=true by decide,↓reduceIte,hb2']
    rfl
  set s3:=(s2.setReg .x11 (word base)).setPC 0x3498
  have h3 : Steps verifyImage s3 1 1 ((s3.setReg .x10 (word (base + 4 * l.val))).setPC 0x349c):=by
    refine step_htExit (off:=15) (m := .alu .x10 (.w .add) (.reg .x10) (.reg .x11)) (c:=1) (by decide) rfl rfl rfl ?_
    have ha:=addw_exit_code l base (by omega)
    simp only [Micro.exec,BinOp.eval,wordResult,Src.eval,s3,s2,pc_setPC,getReg_setPC,
      getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    change some ((s3.setReg .x10 _).setPC _)=_
    rw [ha]; rfl
  set s4:=(s3.setReg .x10 (word (base + 4 * l.val))).setPC 0x349c
  have h4 : Steps verifyImage s4 1 1 ((s4.setReg .x0 0x34a0).setPC 0x1070):=by
    refine step_htExit (off:=16) (m := .jal .x0 (0x1070#64 - 0x349c#64)) (c:=1) (by decide) rfl rfl rfl ?_
    simp only [Micro.exec,s4,pc_setPC]; rfl
  set t:=(s4.setReg .x0 0x34a0).setPC 0x1070
  refine ⟨t,(((h0.trans h1).trans h2).trans h3).trans h4,rfl,?_,?_,?_⟩
  · simp [t,s4,s3,s2,s1,getReg_setReg_ite,hsp]
  · simp [t,s4,getReg_setReg_ite]
  · simp only [t,s4,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    exact exit_code_ne_zero base hb1 hb2 l
theorem exit_stub_23 {s : MachineState} {l : Layer}
    (hpc : s.pc=0x3484) (hsp : s.getReg .x2=word 0xfbc250)
    (hl : s.getMem (word 0xfbc2d8)=word l.val) :
    ∃ t,Steps verifyImage s 7 7 t ∧
      t.pc=0x1070∧t.getReg .x2=word 0xfbc250 ∧
      t.getReg .x10=word (23 + 4 * l.val)∧t.getReg .x10 ≠ 0#64:=by
  have h0 : Steps verifyImage s 1 1 ((s.setReg .x10 (word 23)).setPC 0x3488):=by
    refine step_htExit (off:=10) (m := .alu .x10 .add (.reg .x0) (.imm 23#64)) (c:=1) (by decide) hpc rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,getReg_x0_eq,hpc]; rfl
  set s1:=(s.setReg .x10 (word 23)).setPC 0x3488
  have h1 : Steps verifyImage s1 1 1 ((s1.setMem (word 0xfbc2b8) (word 23)).setPC 0x348c):=by
    refine step_htExit (off:=11) (m := .store .d .x2 .x10 104#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hsp1 : s1.getReg .x2=word 0xfbc250:=by simp [s1,getReg_setReg_ite,hsp]
    have hx10 : s1.getReg .x10=word 23:=by simp [s1,getReg_setReg_ite]
    simp only [Micro.exec,hsp1,hx10,StoreKind.write,StoreKind.width,
      show word 0xfbc250 + 104#64=word 0xfbc2b8 from rfl,
      show accessValid (word 0xfbc2b8) 8=true by decide,↓reduceIte]
    rfl
  set s2:=(s1.setMem (word 0xfbc2b8) (word 23)).setPC 0x348c
  have hsp2 : s2.getReg .x2=word 0xfbc250:=by
    simp only [s2,s1,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hsp]
  have hl2 : s2.getMem (word 0xfbc2d8)=word l.val:=by
    change (s1.setMem (word 0xfbc2b8) (word 23)).getMem (word 0xfbc2d8)=word l.val
    rw [MachineState.getMem_setMem_ne (by decide)]
    simp only [s1,MachineState.getMem_setPC,getMem_setReg_eq,hl]
  have hb2 : s2.getMem (word 0xfbc2b8)=word 23:=by
    change (s1.setMem (word 0xfbc2b8) (word 23)).getMem (word 0xfbc2b8)=word 23
    rw [MachineState.getMem_setMem_eq]
  obtain ⟨t,ht,htpc,htsp,htx10,htne⟩ :=
    exit_stub_tail (l:=l) (base:=23) (by decide) (by decide) rfl hsp2 hl2 hb2
  exact ⟨t,(h0.trans h1).trans ht,htpc,htsp,htx10,htne⟩
theorem settle_reject {h : Hash} {s t : MachineState} {qs : Log} {n c b : Nat}
    (w : Walk verifyImage h s t qs n c b)
    (hpc : t.pc=0x1070) (hsp : t.getReg .x2=word 0xfbc250) (hne : t.getReg .x10 ≠ 0#64) :
    Settles h s (qs,none):=by
  have hs:=exit_walk w hpc hsp
  simpa [VerifyWalk.answer,hne] using hs
end A156.VerifyHT
end
section
namespace A156.VerifyHT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Clock.Local.Layer
open A156.LinkedDecode A156.Flow A156.VerifyHT.Tables
attribute [local irreducible] verifyImage
def countsPtr (l : Layer) : Nat:=0xfbd680 + 8 * countsWordBase l
def cumulPtr (l : Layer) : Nat:=0xfbd680 + 8 * cumulWordBase l
theorem static_layer_record {s : MachineState} (hs : StaticData s) (l : Layer) (j : Fin 6) :
    s.getMem (word (0xfbd768 + 48 * l.val + 8 * j.val))=Data.record l.val j.val:=by
  have hk : 8 * Data.slot l.val j.val < 272760:=by
    fin_cases l <;> fin_cases j <;> decide
  have heq : word (0xfbd768 + 48 * l.val + 8 * j.val)=word (0xfbd680 + 8 * Data.slot l.val j.val):=by
    unfold Data.slot; congr 1; omega
  rw [heq,hs _ hk]
  exact Data.named_bytes l j
theorem static_layer_w {s : MachineState} (hs : StaticData s) (l : Layer) :
    s.getWord32 (word (0xfbd768 + 48 * l.val))=BitVec.ofNat 32 (alphabet l):=by
  fin_cases l
  · have hr : s.getMem (word 0xfbd768) = Data.record 0 0 := static_layer_record hs 0 ⟨0, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd768)) 0=BitVec.ofNat 32 55; rw [hr]; rfl
  · have hr : s.getMem (word 0xfbd798) = Data.record 1 0 := static_layer_record hs 1 ⟨0, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd798)) 0=BitVec.ofNat 32 44; rw [hr]; rfl
  · have hr : s.getMem (word 0xfbd7c8) = Data.record 2 0 := static_layer_record hs 2 ⟨0, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd7c8)) 0=BitVec.ofNat 32 55; rw [hr]; rfl
  · have hr : s.getMem (word 0xfbd7f8) = Data.record 3 0 := static_layer_record hs 3 ⟨0, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd7f8)) 0=BitVec.ofNat 32 44; rw [hr]; rfl
theorem static_layer_n {s : MachineState} (hs : StaticData s) (l : Layer) :
    s.getWord32 (word (0xfbd768 + 48 * l.val + 4))=BitVec.ofNat 32 (lengthAt l):=by
  fin_cases l
  · have hr : s.getMem (word 0xfbd768) = Data.record 0 0 := static_layer_record hs 0 ⟨0, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd768)) 1=BitVec.ofNat 32 21; rw [hr]; rfl
  · have hr : s.getMem (word 0xfbd798) = Data.record 1 0 := static_layer_record hs 1 ⟨0, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd798)) 1=BitVec.ofNat 32 22; rw [hr]; rfl
  · have hr : s.getMem (word 0xfbd7c8) = Data.record 2 0 := static_layer_record hs 2 ⟨0, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd7c8)) 1=BitVec.ofNat 32 21; rw [hr]; rfl
  · have hr : s.getMem (word 0xfbd7f8) = Data.record 3 0 := static_layer_record hs 3 ⟨0, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd7f8)) 1=BitVec.ofNat 32 22; rw [hr]; rfl
theorem static_layer_sum {s : MachineState} (hs : StaticData s) (l : Layer) :
    s.getWord32 (word (0xfbd768 + 48 * l.val + 8))=BitVec.ofNat 32 (sumAt l):=by
  fin_cases l
  · have hr : s.getMem (word 0xfbd770) = Data.record 0 1 := static_layer_record hs 0 ⟨1, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd770)) 0=BitVec.ofNat 32 437; rw [hr]; rfl
  · have hr : s.getMem (word 0xfbd7a0) = Data.record 1 1 := static_layer_record hs 1 ⟨1, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd7a0)) 0=BitVec.ofNat 32 392; rw [hr]; rfl
  · have hr : s.getMem (word 0xfbd7d0) = Data.record 2 1 := static_layer_record hs 2 ⟨1, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd7d0)) 0=BitVec.ofNat 32 440; rw [hr]; rfl
  · have hr : s.getMem (word 0xfbd800) = Data.record 3 1 := static_layer_record hs 3 ⟨1, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd800)) 0=BitVec.ofNat 32 396; rw [hr]; rfl
theorem static_layer_carry {s : MachineState} (hs : StaticData s) (l : Layer) :
    s.getWord32 (word (0xfbd768 + 48 * l.val + 12))=BitVec.ofNat 32 (Codec.carryRad (layerSlot l)):=by
  fin_cases l
  · have hr : s.getMem (word 0xfbd770) = Data.record 0 1 := static_layer_record hs 0 ⟨1, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd770)) 1=BitVec.ofNat 32 56814; rw [hr]; rfl
  · have hr : s.getMem (word 0xfbd7a0) = Data.record 1 1 := static_layer_record hs 1 ⟨1, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd7a0)) 1=BitVec.ofNat 32 58760; rw [hr]; rfl
  · have hr : s.getMem (word 0xfbd7d0) = Data.record 2 1 := static_layer_record hs 2 ⟨1, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd7d0)) 1=BitVec.ofNat 32 52820; rw [hr]; rfl
  · have hr : s.getMem (word 0xfbd800) = Data.record 3 1 := static_layer_record hs 3 ⟨1, by decide⟩
    change extractWord32 (s.getMem (word 0xfbd800)) 1=BitVec.ofNat 32 53808; rw [hr]; rfl
theorem static_layer_countsPtr {s : MachineState} (hs : StaticData s) (l : Layer) :
    s.getMem (word (0xfbd768 + 48 * l.val + 32))=word (countsPtr l):=by
  fin_cases l
  · exact (static_layer_record hs 0 ⟨4,by decide⟩).trans rfl
  · exact (static_layer_record hs 1 ⟨4,by decide⟩).trans rfl
  · exact (static_layer_record hs 2 ⟨4,by decide⟩).trans rfl
  · exact (static_layer_record hs 3 ⟨4,by decide⟩).trans rfl
theorem static_layer_cumulPtr {s : MachineState} (hs : StaticData s) (l : Layer) :
    s.getMem (word (0xfbd768 + 48 * l.val + 40))=word (cumulPtr l):=by
  fin_cases l
  · exact (static_layer_record hs 0 ⟨5,by decide⟩).trans rfl
  · exact (static_layer_record hs 1 ⟨5,by decide⟩).trans rfl
  · exact (static_layer_record hs 2 ⟨5,by decide⟩).trans rfl
  · exact (static_layer_record hs 3 ⟨5,by decide⟩).trans rfl
abbrev layerTable (l : Layer) : Counts :=
 tables (alphabet l) (sumAt l) ((lengthAt l + 1) / 2)
private theorem layer_table_bounds (l : Layer) :
  8 * (countsWordBase l + ((lengthAt l + 1) / 2) * (sumAt l + 1) + sumAt l) < 272760 ∧
  8 * (cumulWordBase l + 2 * (sumAt l + 1) + 1) < 272760:=by
 fin_cases l <;> decide
theorem static_counts_mem {s : MachineState} (hs : StaticData s) (l : Layer)
    (k j : Nat) (hk : k ≤ (lengthAt l + 1) / 2) (hj : j ≤ sumAt l) :
    s.getMem (word (countsPtr l + 8 * (k * (sumAt l + 1) + j))) =
      word (count (layerTable l) k j) ∧
    count (layerTable l) k j < 2 ^ 64:=by
  have hb:=(layer_table_bounds l).1
  have hmul : k * (sumAt l + 1) ≤ ((lengthAt l + 1) / 2) * (sumAt l + 1) :=
    Nat.mul_le_mul_right _ hk
  have hlt : 8 * (countsWordBase l + k * (sumAt l + 1) + j) < 272760:=by omega
  have haddr : word (countsPtr l + 8 * (k * (sumAt l + 1) + j)) =
      word (0xfbd680 + 8 * (countsWordBase l + k * (sumAt l + 1) + j)):=by
    unfold countsPtr; congr 1; omega
  rw [haddr,hs _ hlt]
  exact (verifyImage_tables_all l).1 k j hk hj
theorem static_cumul_mem {s : MachineState} (hs : StaticData s) (l : Layer)
    (j : Nat) (hj : j ≤ sumAt l + 1) :
    (s.getMem (word (cumulPtr l + 16 * j))).toNat +
      2 ^ 64 * (s.getMem (word (cumulPtr l + 16 * j + 8))).toNat =
      cumSpec l j:=by
  have hb:=(layer_table_bounds l).2
  have hlt0 : 8 * (cumulWordBase l + 2 * j) < 272760:=by omega
  have hlt1 : 8 * (cumulWordBase l + 2 * j + 1) < 272760:=by omega
  have ha0 : word (cumulPtr l + 16 * j)=word (0xfbd680 + 8 * (cumulWordBase l + 2 * j)):=by
    unfold cumulPtr; congr 1; omega
  have ha1 : word (cumulPtr l + 16 * j + 8)=word (0xfbd680 + 8 * (cumulWordBase l + 2 * j + 1)):=by
    unfold cumulPtr; congr 1; omega
  rw [ha0,ha1,hs _ hlt0,hs _ hlt1]
  exact (verifyImage_tables_all l).2.1 j hj
theorem cumSpec_total (l : Layer) : cumSpec l (sumAt l + 1)=nRanks l :=
 (verifyImage_tables_all l).2.2
theorem cumSpec_mono (l : Layer) {j1 j2 : Nat} (h12 : j1 ≤ j2) (h2 : j2 ≤ sumAt l + 1) :
    cumSpec l j1 ≤ cumSpec l j2:=by
  induction h12 with
  | refl=>exact Nat.le_refl _
  | @step m hle ih =>
    have hm : m ≤ sumAt l:=by omega
    have hstep:=cumSpec_succ l m hm
    have hprev:=ih (by omega)
    exact Nat.le_trans hprev (by rw [Nat.succ_eq_add_one,hstep]; exact Nat.le_add_right _ _)
def prefixSum (size : Nat→ Nat) (d0 : Nat) : Nat→ Nat
 | 0=>0
 | k + 1=>prefixSum size d0 k + size (d0 + k)
private theorem prefixSum_succ_shift (size : Nat→ Nat) (d0 m : Nat) :
  prefixSum size d0 (m + 1) = size d0 + prefixSum size (d0 + 1) m := by
 induction m with
 | zero=>simp [prefixSum]
 | succ m ihm =>
  change prefixSum size d0 (m + 1) + size (d0 + (m + 1)) =
   size d0 + (prefixSum size (d0 + 1) m + size (d0 + 1 + m))
  rw [ihm,show d0 + 1 + m=d0 + (m + 1) by omega]
  omega
theorem select_prefix_eq (size : Nat→ Nat) (fuel d0 k r : Nat)
  (hk : k ≤ fuel) (hlo : prefixSum size d0 k ≤ r)
  (hhi : k < fuel→ r < prefixSum size d0 (k + 1)) :
  (k < fuel→ select size fuel d0 r=(d0 + k,r - prefixSum size d0 k)):=by
 induction k generalizing fuel d0 r with
 | zero =>
  intro hlt
  cases fuel with
  | zero=>omega
  | succ fuel' =>
   simp only [prefixSum,Nat.zero_add,Nat.add_zero] at hhi
   simp only [select,if_pos (hhi hlt),Nat.add_zero,prefixSum,Nat.sub_zero]
 | succ k ih =>
  intro hlt
  cases fuel with
  | zero=>omega
  | succ fuel' =>
   have hge : ¬ (r < size d0):=by
    have h1:=prefixSum_succ_shift size d0 k
    omega
   simp only [select,if_neg hge]
   have hlo' : prefixSum size (d0 + 1) k ≤ r - size d0 := by
    have h1:=prefixSum_succ_shift size d0 k; omega
   have hhi' : k < fuel' → r - size d0 < prefixSum size (d0 + 1) (k + 1) := by
    intro _; have h1:=prefixSum_succ_shift size d0 (k + 1); have h2:=hhi hlt; omega
   have hres := ih fuel' (d0 + 1) (r - size d0) (by omega) hlo' hhi' (by omega)
   rw [hres,prefixSum_succ_shift size d0 k]
   congr 1 <;> omega
theorem select_prefix_end (size : Nat→ Nat) (fuel d0 r : Nat)
   (hlo : prefixSum size d0 fuel ≤ r) :
   select size fuel d0 r=(d0 + fuel,r - prefixSum size d0 fuel):=by
 induction fuel generalizing d0 r with
 | zero=>simp [select,prefixSum]
 | succ fuel ih =>
   have hge : ¬ (r < size d0):=by have:=prefixSum_succ_shift size d0 fuel; omega
   simp only [select,if_neg hge]
   rw [ih (d0 + 1) (r - size d0) (by have := prefixSum_succ_shift size d0 fuel; omega),
       prefixSum_succ_shift size d0 fuel]
   congr 1 <;> omega
theorem cumSpec_eq_prefixSum (l : Layer) (j : Nat) (hj : j ≤ sumAt l + 1) :
  cumSpec l j=prefixSum (fun i =>
   count (layerTable l) ((lengthAt l + 1) / 2) i *
   count (layerTable l) (lengthAt l / 2) (sumAt l - i)) 0 j:=by
 induction j with
 | zero=>rfl
 | succ j ih =>
  rw [cumSpec_succ l j (by omega),ih (by omega),prefixSum,Nat.zero_add]
theorem unrank_split_spec (l : Layer) (lo r : Nat)
   (hlo_le : lo ≤ sumAt l)
   (hge : cumSpec l lo ≤ r) (hlt : r < cumSpec l (lo + 1)) :
   let c:=layerTable l
   let a:=(lengthAt l + 1) / 2
   let b:=lengthAt l / 2
   let rem:=r - cumSpec l lo
   let right:=count c b (sumAt l - lo)
   select (fun j=>count c a j * count c b (sumAt l - j)) (sumAt l) 0 r=(lo,rem) ∧
   0 < count c a lo∧0 < right ∧
   rem < count c a lo * right ∧
   rem / 2 ^ 64 < right ∧
   rem / right < count c a lo ∧
   rem % right < right:=by
 dsimp only
 set c:=layerTable l
 set a:=(lengthAt l + 1) / 2
 set b:=lengthAt l / 2
 set rem:=r - cumSpec l lo
 set right:=count c b (sumAt l - lo)
 have hstep : cumSpec l (lo + 1)=cumSpec l lo + count c a lo * right :=
   cumSpec_succ l lo hlo_le
 have hrem_lt : rem < count c a lo * right:=by omega
 have hprod_pos : 0 < count c a lo * right:=by omega
 have ha_pos : 0 < count c a lo:=Nat.pos_of_mul_pos_right hprod_pos
 have hb_pos : 0 < right:=Nat.pos_of_mul_pos_left hprod_pos
 have hca_lt64 : count c a lo < 2 ^ 64 :=
   ((verifyImage_tables_all l).1 a lo (Nat.le_refl _) hlo_le).2
 have hrem_div64 : rem / 2 ^ 64 < right:=by
   rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)]
   have hmul : count c a lo * right < right * 2 ^ 64:=by
     rw [Nat.mul_comm right (2 ^ 64)]
     exact Nat.mul_lt_mul_of_pos_right hca_lt64 hb_pos
   exact Nat.lt_trans hrem_lt hmul
 have hdiv_lt : rem / right < count c a lo:=by
   rw [Nat.div_lt_iff_lt_mul hb_pos]; exact hrem_lt
 have hmod_lt : rem % right < right:=Nat.mod_lt rem hb_pos
 have hsel : select (fun j=>count c a j * count c b (sumAt l - j)) (sumAt l) 0 r=(lo,rem):=by
   by_cases hlt_sum : lo < sumAt l
   · have h1:=select_prefix_eq (fun j=>count c a j * count c b (sumAt l - j))
       (sumAt l) 0 lo r hlo_le
       (by rw [← cumSpec_eq_prefixSum l lo (by omega)]; exact hge)
       (fun _=>by rw [← cumSpec_eq_prefixSum l (lo + 1) (by omega)]; exact hlt) hlt_sum
     rw [← cumSpec_eq_prefixSum l lo (by omega)] at h1
     simpa using h1
   · have hlo_eq : lo = sumAt l := by omega
     subst hlo_eq
     have h1:=select_prefix_end (fun j=>count c a j * count c b (sumAt l - j))
       (sumAt l) 0 r
       (by rw [← cumSpec_eq_prefixSum l (sumAt l) (by omega)]; exact hge)
     rw [← cumSpec_eq_prefixSum l (sumAt l) (by omega)] at h1
     simpa using h1
 exact ⟨hsel,ha_pos,hb_pos,hrem_lt,hrem_div64,hdiv_lt,hmod_lt⟩
theorem half_prefixSum_total (l : Layer) (k u : Nat)
   (hk : k < (lengthAt l + 1) / 2) (hu : u ≤ sumAt l) :
   prefixSum (fun d => if d ≤ u then count (layerTable l) k (u - d) else 0) 0
     (min (u + 1) (alphabet l))=count (layerTable l) (k + 1) u:=by
 rw [count_tables_recurrence (alphabet l) (sumAt l) ((lengthAt l + 1) / 2) k u hk hu]
 have hgen : ∀ m,m ≤ u + 1→
     prefixSum (fun d => if d ≤ u then count (layerTable l) k (u - d) else 0) 0 m =
     ((List.range m).map fun d=>count (layerTable l) k (u - d)).sum:=by
   intro m hm
   induction m with
   | zero=>rfl
   | succ m ih =>
     rw [prefixSum, Nat.zero_add, if_pos (by omega), ih (by omega),
         List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
 exact hgen (min (u + 1) (alphabet l)) (Nat.min_le_left _ _)
theorem half_digit_select (l : Layer) (k u r : Nat)
   (hk : k < (lengthAt l + 1) / 2) (hu : u ≤ sumAt l)
   (hr : r < count (layerTable l) (k + 1) u) :
   let size:=fun d=>if d ≤ u then count (layerTable l) k (u - d) else 0
   ∃ d < min (u + 1) (alphabet l),
     prefixSum size 0 d ≤ r ∧
     r < prefixSum size 0 (d + 1) ∧
     select size (alphabet l) 0 r=(d,r - prefixSum size 0 d) ∧
     r - prefixSum size 0 d < count (layerTable l) k (u - d):=by
 intro size
 have htot : r < prefixSum size 0 (min (u + 1) (alphabet l)):=by
   rw [half_prefixSum_total l k u hk hu]; exact hr
 have hex : ∀ m,r < prefixSum size 0 m→
     ∃ d < m,prefixSum size 0 d ≤ r∧r < prefixSum size 0 (d + 1):=by
   intro m hm
   induction m with
   | zero=>simp [prefixSum] at hm
   | succ m ih =>
     by_cases hlt : r < prefixSum size 0 m
     · obtain ⟨d,hd,h1,h2⟩:=ih hlt
       exact ⟨d,by omega,h1,h2⟩
     · exact ⟨m,by omega,by omega,hm⟩
 obtain ⟨d,hd,h1,h2⟩:=hex (min (u + 1) (alphabet l)) htot
 have hd_u : d ≤ u:=by omega
 have hd_w : d < alphabet l:=by omega
 have hsel : select size (alphabet l) 0 r=(d,r - prefixSum size 0 d):=by
   simpa using select_prefix_eq size (alphabet l) 0 d r (by omega) h1 (fun _=>h2) hd_w
 have hrem_lt : r - prefixSum size 0 d < count (layerTable l) k (u - d):=by
   have h2' : r < prefixSum size 0 d + (if d ≤ u then count (layerTable l) k (u - d) else 0) := by
     simpa only [prefixSum,Nat.zero_add] using h2
   rw [if_pos hd_u] at h2'
   omega
 exact ⟨d,hd,h1,h2,hsel,hrem_lt⟩
theorem half_end_zero (l : Layer) (u r : Nat) (hu : u ≤ sumAt l)
  (hr : r < count (layerTable l) 0 u) : u=0∧r=0:=by
 rw [count_tables_zero (alphabet l) (sumAt l) ((lengthAt l + 1) / 2) u hu] at hr
 split at hr <;> omega
theorem half_length (c : Counts) (w k u r : Nat) : (half c w k u r).length=k:=by
 induction k generalizing u r with
 | zero=>rfl
 | succ k ih=>simp [half,ih]
theorem unrank_length (l : Layer) (r : Nat) : (unrank l r).length=lengthAt l:=by
 unfold unrank
 rw [List.length_append,half_length,half_length]
 fin_cases l <;> decide
end A156.VerifyHT
end
