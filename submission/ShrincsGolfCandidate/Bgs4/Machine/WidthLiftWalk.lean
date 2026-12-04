import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.WidthProjected
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthLift
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base OracleComp OracleSpec
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

abbrev Post (α : Type) := MachineState → α → ExecCost → Prop
def plain (n c : Nat) : ExecCost := ⟨n,c,0,0⟩
def hashCost (q : Query) : ExecCost := ⟨1,130*q.blocks,q.blocks,1⟩
inductive Walk (img : Image) {α : Type} :
    MachineState → OracleComp HashSpec α → Post α → Prop where
  | done {s a P} : P s a ExecCost.zero → Walk img s (pure a) P
  | block {s t n c p P} (st : Steps img s n c t) :
      Walk img t p (fun u a d => P u a ((plain n c).add d)) → Walk img s p P
  | query {s q f P} (op : fetch img s=some (.base .ECALL)) (tag : s.getReg .x5=0#64)
      (valid : hashArgumentsValid s=true) (arg : hashInput s=q) :
      (∀ raw, Walk img (writeHash s raw) (f raw)
        (fun u a d => P u a ((hashCost q).add d))) →
      Walk img s (HashSpec.query q >>= f) P

theorem Walk.conseq {img : Image} {α : Type} {s : MachineState} {p : OracleComp HashSpec α} {P Q : Post α}
    (h : Walk img s p P) (imp : ∀ u a d,P u a d → Q u a d) : Walk img s p Q := by
  induction h generalizing Q with
  | done post => exact .done (imp _ _ _ post)
  | block run _ ih => exact .block run (ih (fun u a d k => imp u a _ k))
  | query op tag valid arg _ ih => exact .query op tag valid arg (fun r => ih r (fun u a d k => imp u a _ k))

theorem Walk.some {img : Image} {α : Type} {s : MachineState} {p : OracleComp HashSpec α} {P : Post α}
    (h : Walk img s p P) : ∃ u a c,P u a c := by
  induction h with
  | done post => exact ⟨_,_,_,post⟩
  | block _ _ ih => obtain ⟨u,a,c,x⟩ := ih;exact ⟨u,a,_,x⟩
  | query _ _ _ _ _ ih => obtain ⟨u,a,c,x⟩ := ih 0;exact ⟨u,a,_,x⟩

theorem Walk.bind {img : Image} {α β : Type} {s : MachineState} {p : OracleComp HashSpec α}
    {q : α → OracleComp HashSpec β} {P : Post α} {R : Post β}
    (a : Walk img s p P) (b : ∀ t v c,P t v c → Walk img t (q v)
      (fun u x d => R u x (c.add d))) : Walk img s (p >>= q) R := by
  induction a generalizing R with
  | done post => rw [pure_bind];exact (b _ _ _ post).conseq (fun u x d h => by simpa using h)
  | block run _ ih =>
    refine .block run (ih ?_)
    intro t v c h
    exact (b _ _ _ h).conseq (fun u x d h' => by simpa only [ExecCost.add_assoc] using h')
  | query op tag valid arg _ ih =>
    rw [bind_assoc]
    refine .query op tag valid arg (fun r => ih r ?_)
    intro t v c h
    exact (b _ _ _ h).conseq (fun u x d h' => by simpa only [ExecCost.add_assoc] using h')

theorem Walk.sim {img : Image} {α : Type} {s : MachineState} {p : OracleComp HashSpec α} {P : Post α}
    (h : Walk img s p P) (m : Nat) (bound : ∀ t a c,P t a c → c.steps≤m) : Base.SimRun img s p m P := by
  induction h generalizing m with
  | done post =>
    intro fuel _ β cont R finish
    rw [pure_bind]
    have z := finish _ _ _ post (by simp [ExecCost.zero])
    simpa only [ExecCost.zero,Nat.sub_zero,Nat.zero_add,Rv.charge_zero] using z
  | @block s t n cyc p P run rest ih =>
    obtain ⟨_,_,d,hd⟩ := rest.some
    have head := bound _ _ _ hd
    change n+d.steps≤m at head
    have sub := ih (m-n) (fun u a c hp => by have z := bound _ _ _ hp;change n+c.steps≤m at z;omega)
    refine (Base.SimRun.steps_then run sub).conseq (by omega) ?_
    rintro u a c ⟨c',post,_,rfl⟩ _
    exact post
  | @query s q f P op tag valid arg rest ih =>
    obtain ⟨_,_,d,hd⟩ := (rest 0).some
    have head := bound _ _ _ hd
    change 1+d.steps≤m at head
    have hq := Base.SimRun.of_hash op tag valid arg
    refine (Base.SimRun.bind hq (m₂:=m-1) (ideal₂:=f)
      (P₂:=fun _ _ c u a d => P u a (c.add d)) ?_).conseq (by omega) ?_
    · rintro t ans c ⟨rfl,rfl⟩ _
      apply ih ans
      intro u a d hp
      have z := bound _ _ _ hp;change 1+d.steps≤m at z;omega
    · rintro u a c ⟨t,v,c1,c2,_,_,post,_,rfl⟩ _;exact post
#print axioms Walk.sim
end ShrincsGolfCandidate.Bgs4.Machine.WidthLift
