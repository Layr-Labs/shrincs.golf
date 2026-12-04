import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftWalk
import ShrincsGolfCandidate.Bgs4.WidthLift
import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectHash
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthLift
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base OracleComp OracleSpec
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

def trans {α : Type} (p : OracleComp HashSpec α) : OracleComp HashSpec α :=
  OracleComp.construct pure (fun q _ next => qQuery q >>= fun raw => next (WidthProject.answer q raw)) p

@[simp] theorem trans_pure {α : Type} (a : α) : trans (pure a)=pure a := rfl
theorem trans_bind {α β : Type} (p : OracleComp HashSpec α) (k : α → OracleComp HashSpec β) :
    trans (p >>= k)=(trans p >>= fun v => trans (k v)) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q f ih =>
    rw [bind_assoc]
    change (qQuery q >>= fun raw => trans (f (WidthProject.answer q raw) >>= k))=
      ((qQuery q >>= fun raw => trans (f (WidthProject.answer q raw))) >>= fun v => trans (k v))
    rw [bind_assoc];exact bind_congr fun raw => ih _

theorem trans_typed {α : Type} (p : OracleComp HashSpec α)
    (ty : Budgets.OnlyQueries (fun q => ∀ a,WidthProject.answer q a=WidthAction.reply WidthProjected.wots q a) p) :
    trans p=WidthProjected.run p := by
  induction p using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q f ih =>
    change (qQuery q >>= fun raw => trans (f (WidthProject.answer q raw)))=
      (qQuery q >>= fun raw => WidthProjected.run (f (WidthAction.reply WidthProjected.wots q raw)))
    apply bind_congr;intro raw
    have e : WidthProject.answer q raw=WidthAction.reply WidthProjected.wots q raw := ty.1 raw
    rw [e];exact ih _ (ty.2 _)

structure Within (logical real : ExecCost) : Prop where
  steps : real.steps ≤ logical.steps+62*logical.calls
  cycles : real.cycles ≤ logical.cycles+62*logical.calls
  blocks : real.blocks=logical.blocks
  calls : real.calls=logical.calls

theorem Within.refl (a : ExecCost) : Within a a := ⟨by omega,by omega,rfl,rfl⟩
theorem Within.add {a b x y : ExecCost} (hx : Within a x) (hy : Within b y) : Within (a.add b) (x.add y) := by
  obtain ⟨s,c,h,k⟩ := hx;obtain ⟨s',c',h',k'⟩ := hy
  constructor <;> simp only [ExecCost.add] <;> omega

def Run (img : Image) (s : MachineState) {α : Type} (p : OracleComp HashSpec α) (m : Nat) (P : Post α) :=
  Walk img s (trans p) (fun t a real => ∃ l,P t a l ∧ l.steps≤m ∧ Within l real)

theorem Run.conseq {img s} {α : Type} {p : OracleComp HashSpec α} {m₁ m₂} {P Q : Post α}
    (h : Run img s p m₁ P) (more : m₁≤m₂) (imp : ∀ t a c,P t a c → c.steps≤m₁ → Q t a c) :
    Run img s p m₂ Q := by
  apply Walk.conseq h
  rintro t a real ⟨c,post,bound,hreal⟩
  exact ⟨c,imp t a c post bound,bound.trans more,hreal⟩

theorem Run.bind {img s} {α β : Type} {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : Post α} {P₂ : MachineState → α → ExecCost → Post β}
    (h : Run img s ideal₁ m₁ P₁)
    (k : ∀ t a c,P₁ t a c → c.steps≤m₁ → Run img t (ideal₂ a) m₂ (P₂ t a c)) :
    Run img s (ideal₁ >>= ideal₂) (m₁+m₂)
      (fun u b c => ∃ t a c₁ c₂,P₁ t a c₁ ∧ c₁.steps≤m₁ ∧ P₂ t a c₁ u b c₂ ∧ c₂.steps≤m₂ ∧ c=c₁.add c₂) := by
  unfold Run
  rw [trans_bind]
  apply Walk.bind h
  rintro t a actual ⟨c,hp,hb,hc⟩
  apply Walk.conseq (k t a c hp hb)
  rintro u b real ⟨d,post,bd,rel⟩
  exact ⟨c.add d,⟨t,a,c,d,hp,hb,post,bd,rfl⟩,Nat.add_le_add hb bd,hc.add rel⟩

theorem Run.of_steps_val {img s t n c} {α : Type} (a : α) (step : Steps img s n c t) :
    Run img s (pure a) n (fun u v d => u=t ∧ v=a ∧ d=⟨n,c,0,0⟩) := by
  refine Walk.block step (.done ⟨plain n c,⟨rfl,rfl,rfl⟩,le_rfl,?_⟩)
  simpa using Within.refl (plain n c)

theorem Run.of_steps {img s t n c} (step : Steps img s n c t) :
    Run img s (pure ()) n (fun u _ d => u=t ∧ d=⟨n,c,0,0⟩) :=
  (of_steps_val () step).conseq le_rfl (fun _ _ _ h _ => ⟨h.1,h.2.2⟩)

theorem Run.steps_then {img s t k cyc} {α : Type} {p : OracleComp HashSpec α} {m} {P : Post α}
    (step : Steps img s k cyc t) (h : Run img t p m P) :
    Run img s p (k+m) (fun u a c => ∃ c',P u a c' ∧ c'.steps≤m ∧ c=(plain k cyc).add c') := by
  apply Walk.block step
  apply Walk.conseq h
  rintro u a actual ⟨c,post,bd,x⟩
  exact ⟨(plain k cyc).add c,⟨c,post,bd,rfl⟩,Nat.add_le_add_left bd k,(Within.refl _).add x⟩

theorem Run.then_steps {img s} {α : Type} {p : OracleComp HashSpec α} {m k cyc : Nat} {P : Post α}
    {f : MachineState → MachineState} (h : Run img s p m P)
    (step : ∀ t a c,P t a c → c.steps≤m → Steps img t k cyc (f t)) :
    Run img s p (m+k) (fun u a c => ∃ t c',P t a c' ∧ c'.steps≤m ∧ u=f t ∧ c=c'.add (plain k cyc)) := by
  have hb' := h.bind (ideal₂:=fun a => pure a)
    (P₂:=fun t a _ u b d => u=f t ∧ b=a ∧ d=plain k cyc)
    (fun t a c hp hc => of_steps_val a (step t a c hp hc))
  rw [bind_pure] at hb'
  refine hb'.conseq le_rfl ?_
  rintro u b c ⟨t,a,d,v,pd,bd,post,_,he⟩ _
  obtain ⟨hu,rfl,rfl⟩ := post
  exact ⟨_,_,pd,bd,hu,he⟩

theorem Run.map {img s} {α β : Type} {p : OracleComp HashSpec α} {m} {P : Post α}
    (f : α → β) (h : Run img s p m P) : Run img s (f <$> p) m (fun t b c => ∃ a,P t a c ∧ b=f a) := by
  rw [map_eq_bind_pure_comp]
  have h' := h.bind (ideal₂:=pure ∘ f) (m₂:=0)
    (P₂:=fun t a _ u b d => u=t ∧ b=f a ∧ d=ExecCost.zero)
    (fun t a _ _ _ => of_steps_val (f a) (Steps.refl t))
  refine h'.conseq (by omega) ?_
  rintro u b d ⟨t,a,c,e,hp,_,⟨rfl,rfl,rfl⟩,_,rfl⟩ _
  exact ⟨a,by simpa using hp,rfl⟩

theorem Run.realize {img s} {α : Type} {p : OracleComp HashSpec α} {m n} {P Q : Post α}
    (h : Run img s p m P)
    (bound : ∀ t a c r,P t a c → c.steps≤m → Within c r → r.steps≤n ∧ Q t a r) :
    Base.SimRun img s (trans p) n Q := by
  refine (Walk.sim h n ?_).conseq le_rfl ?_
  · rintro t a r ⟨c,hp,bd,rel⟩;exact (bound t a c r hp bd rel).1
  · rintro t a r ⟨c,hp,bd,rel⟩ _;exact (bound t a c r hp bd rel).2
#print axioms Run.realize
end ShrincsGolfCandidate.Bgs4.Machine.WidthLift
