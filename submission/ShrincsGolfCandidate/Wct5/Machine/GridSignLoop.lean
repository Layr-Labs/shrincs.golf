import ShrincsGolfCandidate.Wct5.Machine.GridSignBlocks
import ShrincsGolfCandidate.Wct5.Machine.GridChoose
import ShrincsGolfCandidate.Wct5.BipCombinadic

namespace ShrincsGolfCandidate.Wct5.Machine.GridSignLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.BipGrid Rv Helpers Images GridSignBlocks
set_option maxRecDepth 14000
set_option maxHeartbeats 600000

theorem signChooseAt : CodeAt signImage 0x1c94#64 GridChoose.chooseCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def GapsInWord : Word → List Nat → Prop
  | _, [] => True
  | w, d::ds => (w &&& 255#64) = BitVec.ofNat 64 d ∧ GapsInWord (w >>> 8) ds

def clob : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x20,.x21,.x22,.x23]

private theorem pre_frame (s : MachineState) : RegsPreserved [.x5,.x6,.x20,.x21] s (preState s) :=
  SymState.regsPreserved (st := preSym.res.st) (by decide) s _
private theorem call_frame (s : MachineState) : RegsPreserved [.x7] s (callState s) :=
  SymState.regsPreserved (st := callSym.res.st) (by decide) s _
private theorem post_frame (s : MachineState) : RegsPreserved [.x5,.x22,.x23] s (postState s) :=
  SymState.regsPreserved (st := postSym.res.st) (by decide) s _

/-- Rank five high bytes in low-to-high order, exiting early if the total exceeds the simplex. -/
theorem loop_spec (s : MachineState) (seen todo : List Nat) (hp : s.pc = 0x1b88#64)
    (hne : todo ≠ []) (hlen : seen.length + todo.length = 5) (hsum : seen.sum ≤ 146)
    (hsmall : ∀ a ∈ todo, a < 256) (hgaps : GapsInWord (s.getReg .x20) todo)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (seen.sum+seen.length) - 1#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (seen.length+1))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (rank seen)) :
    ∃ (t : MachineState) (steps cycles : Nat), Steps signImage s steps cycles t ∧
      steps ≤ 100*todo.length ∧ cycles ≤ 100*todo.length ∧ RegsPreserved clob s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      (if seen.sum + todo.sum ≤ 142 then
        t.pc=0x1bb4#64 ∧ t.getReg .x23 = BitVec.ofNat 64 (rank (todo.reverse ++ seen))
      else t.pc=0x10bc#64) := by
  induction todo generalizing s seen with
  | nil => contradiction
  | cons d ds ih =>
    have hd := hsmall d (by simp)
    have hlen' : seen.length+ds.length+1=5 := by simpa [Nat.add_assoc] using hlen
    have hk0 : 0 < seen.length+1 := by omega
    have hk5 : seen.length+1 ≤ 5 := by omega
    let n := d + seen.sum + seen.length
    have hn64 : n < 2^64 := by dsimp [n]; omega
    obtain ⟨hdword, htail⟩ := hgaps
    have hv : s.getReg .x21 + (s.getReg .x20 &&& 255#64) + 1#64 = BitVec.ofNat 64 n := by
      rw [h21,hdword]
      rw [show ∀ (a b : Word), a-1#64+b+1#64=a+b by
        intro a b
        rw [BitVec.add_assoc,BitVec.add_comm b,← BitVec.add_assoc,BitVec.sub_add_cancel], bv_ofNat_add]
      congr 1; dsimp [n]; omega
    have hpre : (preState s).getReg .x21 = BitVec.ofNat 64 n := hv
    have hprepc : (preState s).pc = if n<147 then 0x1ba0#64 else 0x10bc#64 := by
      change (if !(BitVec.ult (s.getReg .x21 + (s.getReg .x20 &&& 255#64) + 1#64) 147#64) then _ else _) = _
      rw [hv]
      change n < 18446744073709551616 at hn64
      by_cases h : n < 147 <;> simp [BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn64,E.eval,h] <;> omega
    have preRun : Steps signImage s 6 6 (preState s) := preSteps s hp
    by_cases hn : n<147
    · have hcall := callSteps (preState s) (by simpa [hn] using hprepc)
      let v := callState (preState s)
      have hcf := call_frame (preState s)
      have hpf := pre_frame s
      obtain ⟨w,ns,cs,hchoose,hns,hcs,hpcw,hval,hfr,hm⟩ :=
        GridChoose.choose_spec signChooseAt v rfl n (seen.length+1) hn hk0 hk5
          ((hcf .x21 (by decide)).trans hpre)
          ((hcf .x22 (by decide)).trans ((hpf .x22 (by decide)).trans h22))
      have hret : w.pc=0x1ba4#64 := hpcw.trans (by change (7076#64 &&& ~~~1#64) = _; decide)
      let u := postState w
      have hpost := post_frame w
      have h10 : w.getReg .x10 = BitVec.ofNat 64 (n.choose (seen.length+1)) := hval
      have hw21 : w.getReg .x21 = BitVec.ofNat 64 n :=
        (hfr .x21 (by decide)).trans ((hcf .x21 (by decide)).trans hpre)
      have hw22 : w.getReg .x22 = BitVec.ofNat 64 (seen.length+1) :=
        (hfr .x22 (by decide)).trans ((hcf .x22 (by decide)).trans ((hpf .x22 (by decide)).trans h22))
      have hw23 : w.getReg .x23 = BitVec.ofNat 64 (rank seen) :=
        (hfr .x23 (by decide)).trans ((hcf .x23 (by decide)).trans ((hpf .x23 (by decide)).trans h23))
      have hu22 : u.getReg .x22 = BitVec.ofNat 64 ((d::seen).length+1) := by
        change w.getReg .x22 + 1#64 = _
        rw [hw22,show (1#64 : Word)=BitVec.ofNat 64 1 by rfl,bv_ofNat_add]; rfl
      have hu21 : u.getReg .x21 = BitVec.ofNat 64 ((d::seen).sum+(d::seen).length)-1#64 := by
        rw [hpost .x21 (by decide),hw21]
        simp only [List.sum_cons,List.length_cons]
        rw [show d+seen.sum+(seen.length+1)=n+1 by dsimp [n]; omega]
        rw [← bv_ofNat_add n 1]
        exact (BitVec.add_sub_cancel _ _).symm
      have hu23 : u.getReg .x23 = BitVec.ofNat 64 (rank (d::seen)) := by
        change w.getReg .x23 + w.getReg .x10 = _
        rw [hw23,h10,bv_ofNat_add,Nat.add_comm]; rfl
      have hu20 : u.getReg .x20 = s.getReg .x20 >>> 8 :=
        (hpost .x20 (by decide)).trans ((hfr .x20 (by decide)).trans ((hcf .x20 (by decide)).trans rfl))
      have hpcu : u.pc = if ds=[] then 0x1bb4#64 else 0x1b88#64 := by
        change (if w.getReg .x22 + 1#64 != 6#64 then _ else _) = _
        rw [hw22,show (1#64 : Word)=BitVec.ofNat 64 1 by rfl,bv_ofNat_add]
        by_cases he : ds=[]
        · subst ds; simp at hlen'; rw [if_pos rfl, show seen.length=4 by omega]; rfl
        · have hpos : 0<ds.length := List.length_pos_iff.mpr he
          have hne : BitVec.ofNat 64 (seen.length+1+1) ≠ 6#64 := by
            intro h
            have e := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show seen.length+1+1<2^64 by omega)] at e
            omega
          simp [he,hne,E.eval]
      have whole : Steps signImage s (6+1+ns+4) (6+1+cs+4) u :=
        ((preRun.trans hcall).trans hchoose).trans (postSteps w hret)
      have frame : RegsPreserved clob s u :=
        ((hpf.mono (c₂:=clob) (by decide)).trans (hcf.mono (c₂:=clob) (by decide)) (fun _ h => h)
        (fun _ h => h)).trans (hfr.trans hpost (c:=clob) (by decide) (by decide)) (fun _ h => h) (fun _ h => h)
      have mem (a : Word) : u.getMem a = s.getMem a := hm a
      by_cases he : ds=[]
      · subst ds
        have hlen4 : seen.length=4 := by simp at hlen'; omega
        have hsum' : seen.sum+(d::[]).sum ≤ 142 := by dsimp [n] at hn; simp; omega
        refine ⟨u,_,_,whole,?_,?_,frame,mem,?_⟩
        · simp; omega
        · simp; omega
        · rw [if_pos hsum']; exact ⟨by simpa using hpcu,by simpa using hu23⟩
      · obtain ⟨z,ns',cs',hz,hns',hcs',hfr',hm',hend⟩ := ih u (d::seen)
          (by simpa [he] using hpcu) he (by simp; omega) (by simp; dsimp [n] at hn; omega)
          (fun a ha => hsmall a (by simp [ha])) (by rw [hu20]; exact htail) hu21 hu22 hu23
        refine ⟨z,_,_,whole.trans hz,?_,?_,frame.trans hfr' (fun _ h => h) (fun _ h => h),
          fun a => (hm' a).trans (mem a),?_⟩
        · simp; omega
        · simp; omega
        · simpa only [List.sum_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
            Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hend
    · have himp : ¬seen.sum+(d::ds).sum ≤ 142 := by simp; dsimp [n] at hn; omega
      exact ⟨_,6,6,preRun,by simp; omega,by simp; omega,(pre_frame s).mono (by decide),
        fun _ => rfl,by rw [if_neg himp]; simpa only [if_neg hn] using hprepc⟩

end ShrincsGolfCandidate.Wct5.Machine.GridSignLoop
