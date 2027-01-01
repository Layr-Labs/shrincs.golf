-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.PriceFTS

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156 A156.Digest A156.Sampling A156.KG.Chain A156.VerifyWalk
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal A156.VerifyWalk.Owner A156.VerifyWalk.HTCaller
open A156.KeyExit A156.Trace
attribute [local irreducible] verifyImage A156.Trace.play Frozen.recover Frozen.verifier
open A156.VerifyWalk.Ranks
namespace Rebuilt.VerifyWalk.Ranks
variable {s : MachineState}
def RootMatch (s : MachineState) (r : Reg) (v : Word) : Prop :=
  ∃ d : Draw, s.getReg r = rootAddr (guard d) d.root.val ∧ v = payload d 0
def chk0 (s : MachineState) (q : Payload) := RootMatch (before0 s q) .x16 (q 0)
theorem root_read {r : Reg} (_h : Data s) (d : Draw)
    (a : s.getReg r=rootAddr (guard d) d.root.val) :
    RootMatch s r (payload d 0) := ⟨d,a,rfl⟩

theorem Marked.static {s t : MachineState} (h : Marked s t) (d : Data s) : Data t:=by
 intro k hk
 have ha : 0xfce680 ≤ (word (0xfce680+8*k)).toNat:=by rw [word_num (by omega)];omega
 apply Eq.trans _ (d k hk)
 apply h
 · intro e;rw [e] at ha;revert ha;decide
 · omega
theorem const27 (d : Data s) :
  (s.getMem (word 0xfce758)).toNat=0x6f3a14e59dd4f17d:=by
 rw [show 0xfce758=0xfce680 + 8*27 by decide,Rebuilt.Clock.Local.Layer.original d _ (by decide) (by left;decide)]
 decide +kernel
theorem const0 (d : Data s) :
  (s.getMem (word 0xfce680)).toNat=0xe47ee74b6150517:=by
 rw [show 0xfce680=0xfce680 + 8*0 by decide,Rebuilt.Clock.Local.Layer.original d _ (by decide) (by left;decide)]
 decide +kernel
theorem const26 (d : Data s) :
  (s.getMem (word 0xfce750)).toNat=0xde7429cb3ba9e3:=by
 rw [show 0xfce750=0xfce680 + 8*26 by decide,Rebuilt.Clock.Local.Layer.original d _ (by decide) (by left;decide)]
 decide +kernel
theorem const19 (d : Data s) :
  (s.getMem (word 0xfce718)).toNat=0xc728e45561c7f:=by
 rw [show 0xfce718=0xfce680 + 8*19 by decide,Rebuilt.Clock.Local.Layer.original d _ (by decide) (by left;decide)]
 decide +kernel
theorem const5 (d : Data s) :
  (s.getMem (word 0xfce6a8)).toNat=67377982590802:=by
 rw [show 0xfce6a8=0xfce680 + 8*5 by decide,Rebuilt.Clock.Local.Layer.original d _ (by decide) (by left;decide)]
 decide +kernel
theorem const23 (d : Data s) :
  (s.getMem (word 0xfce738)).toNat=0x4ec4ec4ec4ec4ec5:=by
 rw [show 0xfce738=0xfce680 + 8*23 by decide,Rebuilt.Clock.Local.Layer.original d _ (by decide) (by left;decide)]
 decide +kernel
theorem const20 (d : Data s) :
  (s.getMem (word 0xfce720)).toNat=6822020737318622:=by
 rw [show 0xfce720=0xfce680 + 8*20 by decide,Rebuilt.Clock.Local.Layer.original d _ (by decide) (by left;decide)]
 decide +kernel
theorem const24 (d : Data s) :
  (s.getMem (word 0xfce740)).toNat=0x7751aeaad271:=by
 rw [show 0xfce740=0xfce680 + 8*24 by decide,Rebuilt.Clock.Local.Layer.original d _ (by decide) (by left;decide)]
 decide +kernel
theorem const17 (d : Data s) :
  (s.getMem (word 0xfce708)).toNat=0x699a6180d692163:=by
 rw [show 0xfce708=0xfce680 + 8*17 by decide,Rebuilt.Clock.Local.Layer.original d _ (by decide) (by left;decide)]
 decide +kernel
structure Contract (s : MachineState) (q : Payload) : Prop where
 addr0 : chk0 s q
 addr1 : chk1 s q
 addr2 : chk2 s q
 addr3 : chk3 s q
 addr4 : chk4 s q
 addr5 : chk5 s q
 addr6 : chk6 s q
 addr7 : chk7 s q
 addr8 : chk8 s q
 addr9 : chk9 s q
 addr10 : chk10 s q
 addr11 : chk11 s q
 addr12 : chk12 s q
 addr13 : chk13 s q
theorem half_entry (h : Data s) (base l : Nat) (rows : List (List Nat))
   (cert : consume halfRead 4 l (rows.map foldDigits) (jumpBytes (8*base))=true)
   (bound : 8*base + 2*(l + rows.length) ≤ 66560) (hl : l < 4) (hb : 8192 ≤ base)
   (i : Nat) (hi : i < rows.length) :
   let addr:=word (0xfce680 + 8*base + 2*(l+i))
   accessValid addr 2=true∧(s.getHalfword addr).toNat=foldDigits (rows.getD i []):=by
 let addr:=word (0xfce680 + 8*base + 2*(l+i))
 have z : addr.toNat=0xfce680 + 8*base + 2*(l+i):=word_num (by omega)
 have row:=consume_at halfRead 4 (.inr rfl) _ _ _ i hl (by rw [List.length_map];exact hi) cert
 rw [jump_exact (by omega),List.drop_drop,packed_at] at row
 change accessValid addr 2=true∧(s.getHalfword addr).toNat=_
 refine ⟨?_,?_⟩
 · simp only [accessValid,rangeValid,MEMORY_BYTES,z,Bool.and_eq_true,decide_eq_true_eq];omega
 let k:=base + ((l+i)/4)
 have adr : alignToDword addr=word (0xfce680+8*k):=by
   apply BitVec.eq_of_toNat_eq
   unfold k
   rw [alignToDword_toNat,z,word_num (by omega)]
   omega
 have off : byteOffset addr / 2=(l+i)%4:=by rw [byteOffset_eq,z];omega
 have eq : 8*k=8*base + 8*((l+i)/4):=by unfold k;omega
 rw [MachineState.getHalfword,adr,off,Rebuilt.Clock.Local.Layer.original h _ (by omega) (by right; unfold k; omega),eq]
 exact row
theorem triple_entry (h : Data s) (i : Nat) (hi : i<52) :
   accessValid (tripleAddr i) 2=true ∧
   (s.getHalfword (tripleAddr i)).toNat=foldDigits (c52List.getD i []):=by
 have y := half_entry h 8237 0 c52List ordinary_book (by rw [c52_length];decide) (by decide) (by decide) i
   (by rw [c52_length];exact hi)
 simpa only [Nat.zero_add,tripleAddr] using y
theorem last_entry (h : Data s) (i : Nat) (hi : i<178) :
   accessValid (lastAddr i) 2=true ∧
   (s.getHalfword (lastAddr i)).toNat=foldDigits (c178List.getD i []):=by
 have y := half_entry h 8192 2 c178List terminal_book (by rw [c178_length];decide) (by decide) (by decide) i
   (by rw [c178_length];exact hi)
 rw [show lastAddr i=word (0xfce680+8*8192+2*(2+i)) by
   apply congrArg word;omega]
 exact y
theorem march_rest (s : MachineState) (q : Payload) (c : Contract s q) :
    Steps verifyImage (row0 s q) 278 371 (before14 s q) := by
 have p0:=Steps.refl (image:=verifyImage) (row0 s q)
 have p1:=(p0.trans (span1_steps (row0 s q) rfl rfl)).trans (row1_steps s q c.addr1)
 have p2:=(p1.trans (span2_steps (row1 s q) rfl rfl)).trans (row2_steps s q c.addr2)
 have p3:=(p2.trans (span3_steps (row2 s q) rfl rfl)).trans (row3_steps s q c.addr3)
 have p4:=(p3.trans (span4_steps (row3 s q) rfl rfl)).trans (row4_steps s q c.addr4)
 have p5:=(p4.trans (span5_steps (row4 s q) rfl rfl)).trans (row5_steps s q c.addr5)
 have p6:=(p5.trans (span6_steps (row5 s q) rfl rfl)).trans (row6_steps s q c.addr6)
 have p7:=(p6.trans (span7_steps (row6 s q) rfl rfl)).trans (row7_steps s q c.addr7)
 have p8:=(p7.trans (span8_steps (row7 s q) rfl rfl)).trans (row8_steps s q c.addr8)
 have p9:=(p8.trans (span9_steps (row8 s q) rfl rfl)).trans (row9_steps s q c.addr9)
 have p10:=(p9.trans (span10_steps (row9 s q) rfl rfl)).trans (row10_steps s q c.addr10)
 have p11:=(p10.trans (span11_steps (row10 s q) rfl rfl)).trans (row11_steps s q c.addr11)
 have p12:=(p11.trans (span12_steps (row11 s q) rfl rfl)).trans (row12_steps s q c.addr12)
 have p13:=(p12.trans (span13_steps (row12 s q) rfl rfl)).trans (row13_steps s q c.addr13)
 have p14:=p13.trans (span14_steps (row13 s q) rfl rfl)
 exact p14
end Rebuilt.VerifyWalk.Ranks
