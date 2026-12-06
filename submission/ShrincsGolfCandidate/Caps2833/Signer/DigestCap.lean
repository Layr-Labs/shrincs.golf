import ShrincsGolfCandidate.Caps2833.Signer.DigestProtected

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.Digest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open private miss from ShrincsGolfCandidate.Caps2833.Signer.DigestLoop
open private rank_lt from ShrincsGolfCandidate.Caps2833.Signer.DigestProtected
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def within (stop:Nat) : Option Opening→Prop
  | none=>True
  | some o=>o.counter<stop
def EndCap (s t:MachineState) (z:Layer) (paths:List (List Nat)) (a:Nat) (os:List Nat) (stop:Nat) (o:Option Opening) :=
  endOfSearch t z paths a os stop o ∧ Side s t ∧ rankValid t z o ∧ within stop o
theorem search_capped (s : MachineState) (p : Logical.Position) (l : Fin 4) (child : Dig) (a : Nat)
    (outer : List Nat) (paths : List (List Nat)) (bl bh : Word) (c n : Nat)
    (pr : LoopHead s p l child bl bh c n)
    (bb : RankArithmetic.value bl bh=a%(params (route p) l).divisor*(params (route p) l).words)
    (small : c+n<2^31) :
    SimRun signImage s (grindProgram p l child a outer paths n c) (42*n) (fun t o z=>
      EndCap s t (params (route p) l) paths a outer (c+n) o ∧
      z.cycles≤(53+ORACLE_QUERY_RISCV_CYCLES)*n ∧ z.blocks=z.calls ∧ z.calls≤n) := by
  induction n generalizing c s with
  | zero=>
    rw [grindProgram]
    apply (SimRun.of_steps_val (none : Option Opening) (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro t o z ⟨rfl,rfl,rfl⟩ _
    exact ⟨⟨⟨by simpa using pr.pc,by simpa using pr.ctr⟩,Side.refl _,trivial,trivial⟩,by simp,rfl,by decide⟩
  | succ n ih=>
    have hpc:s.pc=0x1c18#64:=by simpa using pr.pc
    have hash:=concrete s hpc p l c a child pr.input pr.stackAt pr.divisor pr.mul bl bh pr.lo pr.hi bb pr.words
    let layer:=params (route p) l
    let cont (v : Dig) : OracleComp HashSpec (Option Opening) := match attempt layer paths a outer c v with
      | some o=>pure (some o)
      | none=>grindProgram p l child a outer paths n (c+1)
    have all:=hash.bind (m₂:=4+42*n) (ideal₂:=cont)
      (P₂:=fun _ _ _ t o z=>EndCap s t layer paths a outer (c+(n+1)) o ∧
        z.cycles≤4+(53+ORACLE_QUERY_RISCV_CYCLES)*n ∧ z.blocks=z.calls ∧ z.calls≤n)
      (fun t v z h _=>by
        obtain ⟨id,hi,lo,pair,_⟩:=h
        rcases pair with hpos|hneg
        · have value:=hi hpos
          let rank:=RankArithmetic.value (t.getReg .x11) (t.getReg .x12)
          let o:Opening:=⟨c,a/layer.divisor,selectedNodes layer paths rank,outer⟩
          have ok:attempt layer paths a outer c v=some o:=by unfold attempt;simp [value,o,rank,layer]
          unfold cont
          rw [ok]
          apply (SimRun.of_steps_val (some o) (Steps.refl (image:=signImage) t)).conseq (by omega)
          rintro u o' cz ⟨rfl,rfl,rfl⟩ _
          have side:=id.symm ▸ Side.hit s v pr.stackAt
          have size:=rank_lt (route p) l _ _ _ value
          exact ⟨⟨⟨hpos,(congrArg (fun u : MachineState=>u.getReg .x27) id).trans ((done_regs s v .x27 (by decide)).trans pr.ctr),rfl,rfl,rfl⟩,side,size,by change c<c+(n+1);omega⟩,by simp,rfl,by simp⟩
        · have bad:=miss layer paths a outer c v (lo hneg)
          have head:=head_next pr v (by omega)
          have after:=ih (next (done s v)) (c+1) head (by omega)
          unfold cont
          rw [bad]
          subst t
          apply (SimRun.steps_then (next_steps _ hneg) after).conseq (by omega)
          rintro u o z ⟨cz,⟨ep,cy,bl,ca⟩,_,rfl⟩ _
          refine ⟨⟨by simpa only [show c+(n+1)=c+1+n by omega] using ep.1,
            (Side.retry s v pr.stackAt).trans ep.2.1,ep.2.2.1,by simpa only [show c+(n+1)=c+1+n by omega] using ep.2.2.2⟩,?_,?_,?_⟩ <;> simp only [ExecCost.add,Nat.zero_add] <;> omega)
    rw [grindProgram]
    apply all.conseq (m₂:=42*(n+1)) (by omega)
    rintro t o z ⟨u,v,c1,c2,⟨_,_,_,_,cy1,ca1,bl1⟩,_,⟨ep,cy2,bl2,ca2⟩,_,rfl⟩ _
    refine ⟨ep,?_,?_,?_⟩ <;> simp only [ExecCost.add,Nat.mul_succ] <;> omega

#print axioms search_capped
end ShrincsGolfCandidate.Caps2833.Signer.Digest
