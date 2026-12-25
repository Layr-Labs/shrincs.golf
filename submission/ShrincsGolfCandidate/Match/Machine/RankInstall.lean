-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the x8/x9 interface of the tail unpacker from our level l (as PR 996): the generator's exit sets x8/x9; the pair install passes its cursor fields.
-- Modified 2026-12-17 (Yukon, rank tables generated at start-up on PR 993): the tail unpacker takes the two address registers of the cursor (`tr.src`, `tr.dst`); this install (pair dictionary) stays the verifier's, the signer's is `sg_install` in RankCwInstall.
-- Modified 2026-12-16 by PiHiker. Bridge the compact rank stream and the original read-only tables.
import ShrincsGolfCandidate.Match.Machine.TailFinish
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def entryCode : List (BitVec 32) := [0x00fff437#32, 0x63040413#32, 0x00ffd4b7#32, 0xf8048493#32,
  0x01000db7#32, 0xc90d8d93#32, 0xfff00e13#32, 0xef043283#32,
  0xef843303#32, 0xfe54b823#32, 0xfe64bc23#32]
shrincs_block entryBlock := symRun {} entryCode 0x1000#64 12

variable {im : Image} {pc : Word} {s t : MachineState}

def masks := part 6
def rest := (dataSections.drop 16).flatMap Prod.snd
def compact := masks ++ (Pairs.packet ++ Tail.packed)
def code := entryCode ++ loopCode ++ Tail.code

theorem masks_len : masks.length = 16 := by decide +kernel

theorem rest_len : rest.length = 2128 := by
  have aux (xs : List (Nat × List Byte)) :
      (xs.flatMap Prod.snd).length = ((xs.map fun (a,d) => (a,d.length)).map Prod.snd).sum := by
    rw [List.length_flatMap,List.map_map]
    rfl
  rw [rest,aux,List.map_drop,dataSections_layout]
  rfl

theorem compact_len : compact.length = 2784 := by
  rw [compact,List.length_append,List.length_append,masks_len,Pairs.size,Tail.len]

theorem orig : DpBoot.fixedTail = masks ++ (ranks ++ rest) := by
  have h : dataSections.drop 6 =
      (0xffcf70,part 6) :: (0xffcf80,part 7) :: (0xffd380,part 8) ::
      (0xffd780,part 9) :: (0xffd790,part 10) :: (0xffdf90,part 11) ::
      (0xffdfa0,part 12) :: (0xffe7a0,part 13) :: (0xffe7b0,part 14) ::
      (0xffefb0,part 15) :: dataSections.drop 16 := by rfl
  rw [DpBoot.fixedTail,h,ranks_parts]
  simp only [List.flatMap_cons,List.append_assoc,rest,masks]

theorem init (hc : CodeAt im pc entryCode) (hp : s.pc = pc)
    (m : DataAt masks 0xfff520 s) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = pc+44 ∧
      Cursor t 0xfff530 0xfffb90 0xffcf80 ∧ DataAt masks 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0xffcf80)] s t := by
  have go := symRun_reloc entryBlock rfl hc s hp (by
    simp only [entryBlock.res,Result.obligs,Oblig.all])
  let p := entryBlock.res.pc.eval s + (pc-0x1000#64)
  let t := entryBlock.res.st.toState s p
  refine ⟨t,go,bv_reloc_pc0 _ 44,⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i hi
    rw [masks_len] at hi
    have i2 : i=0 ∨ i=1 := by omega
    rcases i2 with rfl | rfl
    · exact m 0 (by rw [masks_len];decide)
    · exact m 1 (by rw [masks_len];decide)
  · change MemEqOutside _ s (entryBlock.res.st.toState s p)
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [entryBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    have out := hb _ (List.mem_cons_self ..)
    rcases hk with rfl | rfl <;> rintro rfl
    · exact (by decide : ¬((W 0xffcf78).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf78).toNat)) out
    · exact (by decide : ¬((W 0xffcf70).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf70).toNat)) out

/- The short dictionary gives the same 2,572 words, including padding.
There are eight more input tokens because runs longer than eight split. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6500000 in
private theorem paired :
    Pairs.plain Pairs.tokens = flat Tape.entries := by decide +kernel

theorem unpack_loop (h : Loop im pc) (hp : s.pc = pc)
    (r : Cursor s 0xfff530 0xfffb90 0xffcf80)
    (d : DataAt Pairs.packet 0xfff530 s) :
    ∃ t, Steps im s 21712 21712 t ∧ t.pc = pc+72 ∧ DataAt ranks 0xffcf80 t ∧
      MemEqOutside [(0xffcf80,0xfff7b0)] s t ∧ Cursor t 0xfffb90 0xfffb90 0xfff7b0 := by
  obtain ⟨src,dict⟩ := Pairs.init d (by decide) (by decide)
  have hr := run_to h Pairs.tokens (b:=0xfff7b0) (e:=0xfffb90) (d:=0xffcf80) (a:=0xfff530)
    hp r (by decide) (by decide) (by rw [Pairs.num]) (by rw [paired,length_flat])
    (by decide) (by decide) (by decide) src dict
  have cost : 14*Pairs.tokens.length+4*(flat Tape.entries).length=21712 :=
    congrArg₂ (fun m n : Nat => 14*m+4*n) Pairs.num length_flat
  dsimp only at hr
  rw [paired,cost] at hr
  obtain ⟨t,ht,pt,st,f,tr⟩ := hr
  exact ⟨t,ht,pt,(serial_iff (s:=t) (a:=0xffcf80) (flat Tape.entries) (by decide)
    (by rw [length_flat];decide) (by rw [length_flat])).mpr st,f.outside (by decide),tr⟩

/-- Restore the original fixed tail without touching bytes below the masks. -/
theorem install (hc : CodeAt im pc code) (hp : s.pc = pc)
    (d : DataAt compact 0xfff520 s) :
    ∃ t, Steps im s 22699 22699 t ∧ t.pc = pc+244 ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  have hdr : CodeAt im pc entryCode := by
    have h := CodeAt.sub hc 0 11 (by decide)
    rw [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
    exact h
  have loop : CodeAt im (pc+44) loopCode := CodeAt.sub hc 11 18 (by decide)
  rw [compact] at d
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xfff530) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x,y⟩ := DpBoot.split_data (b:=0xfffc90) z (by rw [Pairs.size]) (by rw [Pairs.size])
  obtain ⟨u,su,up,ur,um,uf⟩ := init hdr hp m
  have ux : DataAt Pairs.packet 0xfff530 u := by
    apply DpBoot.keep_data x _ (by rw [Pairs.size];decide)
    intro q hq _
    exact uf q (by simp;omega)
  obtain ⟨t,ut,tp,td,tf,tr⟩ := unpack_loop (setup loop) up ur ux
  have ft : MemEqOutside [(0xffcf70,0xfff7b0)] s t := by
    intro q hq
    simp at hq
    exact (tf q (by simp;omega)).trans (uf q (by simp;omega))
  have tm : DataAt masks 0xffcf70 t := by
    apply DpBoot.keep_data um _ (by rw [masks_len];decide)
    intro q _ hi
    rw [masks_len] at hi
    exact tf q (by simp;omega)
  have ty := Tail.keep y ft (by rw [Tail.len];decide) (by right;decide)
  have tail : CodeAt im (pc+116) Tail.code := CodeAt.sub hc 29 32 (by decide)
  obtain ⟨v,tv,vp,vr,vf⟩ := Tail.install tail (tp.trans (BitVec.add_assoc _ _ _)) tr.src tr.dst ty
  have vm := Tail.keep tm vf (by rw [masks_len];decide) (by left;rw [masks_len];decide)
  have vd := Tail.keep td vf (by rw [ranks_len];decide) (by left;rw [ranks_len])
  rw [orig,show rest=Tail.layout from Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  exact ⟨v,su.trans (ut.trans tv),vp.trans (BitVec.add_assoc _ _ _),
    joinData vm vxy (by rw [masks_len]) (by rw [masks_len]),Tail.merge ft vf (by decide) (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.RankBoot
