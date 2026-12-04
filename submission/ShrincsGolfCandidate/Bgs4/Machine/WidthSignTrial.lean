import ShrincsGolfCandidate.Bgs4.Machine.WidthRouteFlags

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignTrial
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Codebook CodebookHelpers TablesAndCtrs Images WidthRoute
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

abbrev maskMem := [(0x20018,0x200d8)] ++ decodeWotsMem
def stepBound {α : Type} (res : Option α) := if res.isSome then 1650 else 540
def cycleBound {α : Type} (res : Option α) := if res.isSome then 1790 else 680

private def effect : Effect := fun s i fs t => signEffect s i fs t ∧ MemEqOutside WidthSignEmit.range s t

private theorem emitter : Emitter true (fun _ => 0) effect := by
  intro i n m s pos bound _ pc idx mask len
  have loaded : CodeAt (image true) 0x2798#64 WidthSignEmit.code := CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t,st,ret,advance,_,_,regs,frame,each⟩ := WidthSignEmit.emit loaded n i m s pos bound pc idx mask len
  refine ⟨_,t,by omega,st,ret,advance,regs.mono (by decide),?_,Nat.zero_le _,?_,frame⟩
  · intro a out
    apply frame a
    intro rng member
    simp only [WidthSignEmit.range,List.mem_singleton] at member
    subst rng
    have := out (0x20000,0x200d8) (by decide)
    dsimp at *;omega
  · intro a
    rw [each]
    simp only [bits,List.length_ofFn,WidthSignEmit.byte]
    split
    · rename_i h;simp [List.getD_eq_getElem?_getD,show a.toNat-(0x2001d+i)<n by omega]
    · rfl

private theorem maskFrame {s t : MachineState} (m : MemEqOutside WidthSignEmit.range s t) :
    MemEqOutside maskMem s t := fun a ex => m a (fun p hp => ex p (List.mem_append_left _ hp))

private theorem digitFrame {s t : MachineState} (m : MemEqOutside decodeWotsMem s t) :
    MemEqOutside maskMem s t := fun a ex => m a (fun p hp => ex p (List.mem_append_right _ hp))

theorem run (fs : List Bool) (l : Layer) (ans : BitVec 256) (s : MachineState)
    (pc : s.pc=back true-4) (arg : s.getReg .x10=BitVec.ofNat 64 l.val)
    (gp : s.getReg .x3=BitVec.ofNat 64 l.val) (params : HtParamsTableAt s)
    (a0 : s.getMem ADDR_HOUT=ans.extractLsb' 0 64) (a1 : s.getMem (ADDR_HOUT+8#64)=ans.extractLsb' 64 64)
    (count : fs.length=htSigBase l.val) (init : SignFlags fs s) :
    ∃ k c t,k≤stepBound (WidthBook.decode l.val ans) ∧ c≤cycleBound (WidthBook.decode l.val ans) ∧
      Steps WidthImages.signImage s k c t ∧ t.pc=back true ∧ RegsPreserved routeClob s t ∧
      MemEqOutside maskMem s t ∧ FlagResult SignFlags l ans fs t := by
  cases hv : WidthBook.decode l.val ans with
  | none =>
    obtain ⟨k,c,t,kb,cb,st,regs,mem,out⟩ := before_emit true l ans s pc arg gp params a0 a1
    simp only [PrefixResult,hv] at out
    exact ⟨k,c,t,kb,cb,st,out.1,regs,digitFrame mem,by
      simp only [FlagResult,hv];exact ⟨out.2,signFlags_frame (by rw [count];exact (by decide : ∀ q : Layer,htSigBase q.val≤184) l) mem init⟩⟩
  | some v =>
    obtain ⟨k,c,t,kb,cb,st,ret,reg,_,out⟩ := routed_wots true (fun _ => 0) effect
      (fun _ _ _ => rfl) emitter l ans s pc arg gp params a0 a1 (Nat.zero_le _)
    have f := flags_of_routed SignFlags effect signFlags_frame (fun h v e => signFlags_append h v e.1) count init out
    simp only [Routed,hv] at out
    obtain ⟨_,_,a,b,d,e,ma,eb,md,ee,mt⟩ := out
    exact ⟨k,c,t,kb,cb,st,ret,reg,fun x hx => (mt x).trans ((maskFrame ee.2 _ hx).trans ((md _).trans
      ((maskFrame eb.2 _ hx).trans (digitFrame ma _ hx)))),f⟩

#print axioms run
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignTrial
