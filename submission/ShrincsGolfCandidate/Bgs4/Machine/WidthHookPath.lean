import ShrincsGolfCandidate.Bgs4.Machine.WidthHookGraph
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base WidthProject
set_option maxRecDepth 16000
set_option maxHeartbeats 650000
theorem dispatch (s : MachineState) (j : Location) [Code j] (hs : s.pc=j.entry) :
    Steps j.im s 2 2 (s.setPC (if s.getReg .x5=0 then loc j 4 else loc j 644)) := by
  refine (direct s _ _ hs (Code.jump_in (j:=j))).trans (step (Code.check_in (j:=j)) _ _ rfl ?_)
  change some (s.setPC (if (s.getReg .x5 != 0#64) then j.start+644 else j.start+4))=_
  by_cases hz : s.getReg .x5=0#64 <;> simp [hz,loc]

theorem pre (s : MachineState) (j : Location) [Code j] (hs : s.pc=j.entry)
    (hz : s.getReg .x5=0) (hv : hashArgumentsValid s=true) :
    let b := d_tag (s.getMem (s.getReg .x10))
    ∃ k, k≤57 ∧ Steps j.im s k k (s.setPC (hookHash j b)) := by
  let b := d_tag (s.getMem (s.getReg .x10))
  have enter := dispatch s j hs
  rw [if_pos hz,←mark_identity] at enter
  obtain ⟨n,y,hn,run⟩ := route_tag j s (hdr_facts s hv).2.2.1 (s.getReg .x5)
  have op : Op j.im (leafPc j b) (.alu .x5 .add (.reg .x0) (.imm 0)) := by
    cases b with
    | false => exact Code.zero_w (j:=j)
    | true => exact Code.zero_n (j:=j)
  have next : leafPc j b+4=hookHash j b := by cases b <;> simp [leafPc,hookHash,loc,BitVec.add_assoc]
  have z : Steps j.im (mark s (leafPc j b) y) 1 1 (s.setPC (hookHash j b)) := by
    apply step op _ _ rfl
    change some (mark (mark s (leafPc j b) y) (leafPc j b+4) 0)=_
    rw [remark,next,←hz,mark_identity]
  exact ⟨_,by omega,(enter.trans run).trans z⟩

theorem post_wide (s : MachineState) (j : Location) [Code j] (hs : s.pc=j.entry) (a : BitVec 256) :
    Steps j.im (writeHash (s.setPC (hookHash j false)) a) 1 1 (writeHash s a) := by
  rw [hash_pc]
  have next : hookHash j false+4=loc j 612 := by simp [hookHash,loc,BitVec.add_assoc]
  rw [next]
  have run := direct ((writeHash s a).setPC (loc j 612)) _ _ rfl (Code.wide_back (j:=j))
  have same : ((writeHash s a).setPC (loc j 612)).setPC (j.entry+4)=writeHash s a := by rw [←hs];rfl
  rw [same] at run
  exact run

theorem post_narrow (s : MachineState) (j : Location) [Code j] (hs : s.pc=j.entry) (hz : s.getReg .x5=0)
    (hv : hashArgumentsValid s=true) (a : BitVec 256) :
    Steps j.im (writeHash (s.setPC (hookHash j true)) a) 5 5 (writeHash s (clear a)) := by
  let t := writeHash s a
  let dst := s.getReg .x12+16
  let word := t.getMem dst
  let changed := word &&& (~~~1#64)
  let u := t.setMem dst changed
  have dValid := (hdr_facts s hv).2.2.2
  have hpc (n : Nat) : loc j n+4=loc j (n+4) := by
    unfold loc;rw [BitVec.add_assoc];congr 1
    exact (BitVec.ofNat_add ..).symm
  have ld : Steps j.im (t.setPC (loc j 624)) 1 1 (mark t (loc j 628) word) := by
    apply step (Code.load_n (j:=j)) _ _ rfl
    change (if accessValid (s.getReg .x12+16) 8 then some (mark t (loc j 624+4) word) else none)=_
    rw [if_pos dValid,hpc]
  have mask : Steps j.im (mark t (loc j 628) word) 1 1 (mark t (loc j 632) changed) := by
    apply step (Code.mask_n (j:=j)) _ _ rfl
    change some (mark (mark t (loc j 628) word) (loc j 628+4) changed)=_
    rw [remark,hpc]
  have store : Steps j.im (mark t (loc j 632) changed) 1 1 (mark u (loc j 636) changed) := by
    apply step (Code.store_n (j:=j)) _ _ rfl
    change (if accessValid (s.getReg .x12+16) 8 then some (mark u (loc j 632+4) changed) else none)=_
    rw [if_pos dValid,hpc]
  have zero : Steps j.im (mark u (loc j 636) changed) 1 1 (u.setPC (loc j 640)) := by
    apply step (Code.reset_n (j:=j)) _ _ rfl
    change some (mark (mark u (loc j 636) changed) (loc j 636+4) 0)=_
    have hu : u.getReg .x5=0 := hz
    rw [remark,hpc,←hu,mark_identity]
  rw [hash_pc]
  have startp : hookHash j true+4=loc j 624 := hpc 620
  rw [startp]
  have done := direct (u.setPC (loc j 640)) _ _ rfl (Code.back_n (j:=j))
  have ue : u=writeHash s (clear a) := placed _ _
  have finalState : (u.setPC (loc j 640)).setPC (j.entry + 4)= writeHash s (clear a) := by rw [ue,←hs];rfl
  rw [finalState] at done
  exact (((ld.trans mask).trans store).trans zero).trans done

theorem post (s : MachineState) (j : Location) [Code j] (hs : s.pc=j.entry) (hz : s.getReg .x5=0)
    (hv : hashArgumentsValid s=true) (a : BitVec 256) :
    ∃ k, k≤5 ∧ Steps j.im (writeHash (s.setPC (hookHash j (d_tag (s.getMem (s.getReg .x10))))) a) k k
      (writeHash s (answer (hashInput s) a)) := by
  cases flag : d_tag (s.getMem (s.getReg .x10)) with
  | true =>
    rw [answer,if_pos ((classified _ hv).mp flag)]
    exact ⟨5,le_rfl,post_narrow _ _ hs hz hv _⟩
  | false =>
    have nc : ¬cut (hashInput s) := fun h => by have := (classified _ hv).mpr h;rw [flag] at this; contradiction
    rw [answer,if_neg nc]
    exact ⟨1,by decide,post_wide _ _ hs _⟩

end ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
