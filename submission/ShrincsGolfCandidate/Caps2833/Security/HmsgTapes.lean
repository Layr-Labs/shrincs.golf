import ShrincsGolfCandidate.Caps2833.Security.HmsgActiveOrigin
import ShrincsGolfCandidate.Caps2833.Security.TapeSchedule
import ShrincsGolfCandidate.Caps2833.Security.PaidNumeric

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgTape
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecTransfer
open CacheWalk AdaptiveBalance
open scoped ENNReal Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Roll:=Fin (2^256)×(Advance.Answers×Good)
abbrev Sources:=TwoTapes.S Roll Advance.Answer
def rowStep (s:SaltAccount.State)(m:Message)(d:Roll):Transition (Advance.Answer×Option Nat) SaltAccount.State:=
 match s.seeds m with
 | none=>SaltAccount.after s m true ((BitVec.ofFin d.1,d.2.1),d.2.2)
 | some x=>SaltAccount.after s m false ((x,d.2.1),d.2.2)

def one (E:Finset Query):(q:AtomicSpec.Domain)→SaltAccount.State→OracleComp Sources (Transition (AtomicSpec.Range q) SaltAccount.State)
 | .inr m,s=>rowStep s m <$> Sources.query (.inl ())
 | .inl r,s=>if r∈E then match s.cache r with
     | some v=>pure ⟨v,s,false,0⟩
     | none=>SaltAccount.readRaw s r <$> Sources.query (.inr ())
   else pure ⟨(s.cache r).getD 0,s,false,0⟩

def play (E:Finset Query){A:Type}(p:OracleComp AtomicSpec A):SaltAccount.State→OracleComp Sources (Trace A SaltAccount.State):=
 OracleComp.construct (fun x s=>pure ⟨x,s,false,0⟩)
   (fun r _ tail s=>do let v←one E r s;join v <$> tail v.result v.state) p

theorem draw_bind {A B:Type}(p:OracleComp Sources A)(k:A→OracleComp Sources B):
 drawBoth (p >>=k)=(drawBoth p >>=fun v=>drawBoth (k v)):=by
 induction p using OracleComp.inductionOn with
 | pure x=>rw [pure_bind];rfl
 | query_bind q tail ih=>
   rw [bind_assoc]
   rcases q with (⟨⟩|⟨⟩) <;>simp only [drawBoth,construct_query_bind,bind_assoc] <;>exact bind_congr ih

theorem roll_draw {A:Type}(k:Roll→ProbComp A):
 𝒮[($ᵗ Roll) >>= k]=𝒮[($ᵗ Fin (2^256)) >>=fun x=>($ᵗ (Advance.Answers×Good)) >>=fun a=>k (x,a)]:=by
 have law:=Circuit.uniform_product (Fin (2^256)) (Advance.Answers×Good)
 have eq:=congrArg (fun u=>u >>=fun v=>𝒮[k v]) law
 simpa only [←evalSPMF_bind,bind_assoc,pure_bind] using eq

private theorem donor_map (s:SaltAccount.State) (m:Message):
 drawBoth (rowStep s m <$> (Sources.query (.inl ()) : OracleComp Sources Roll))=
 ($ᵗ Roll) >>=fun x=>pure (rowStep s m x):=by
 simp only [map_eq_bind_pure_comp,Function.comp_def,drawBoth,construct_query_bind,construct_pure]
 rfl

attribute [local irreducible] rowMemo installed installRow SaltAccount.after SaltAccount.signed rowStep
theorem draw_one {A:Type}(E:Finset Query)(q:AtomicSpec.Domain)(s:SaltAccount.State)
 (k:Transition (AtomicSpec.Range q) SaltAccount.State→ProbComp A):
 𝒮[drawBoth (one E q s) >>=k]=𝒮[SaltAccount.step E q s >>=k]:=by
 cases q with
 | inr m=>
   have H:drawBoth (one E (.inr m) s)=($ᵗ Roll) >>=fun x=>pure (rowStep s m x):=by
     exact donor_map s m
   rw [H,bind_assoc];simp only [pure_bind]
   rw [roll_draw];cases seed:s.seeds m with
   | none=>
     simp only [rowStep,seed,SaltAccount.step,bind_map_left,Function.comp_def]
     exact SaltAccount.first_draw (fun x a v=>k (SaltAccount.after s m true ((x,a),v)))
   | some x=>
     simp only [rowStep,seed,SaltAccount.step,bind_map_left,Function.comp_def]
     have law:=SaltAccount.old_draw x (fun a=>k (SaltAccount.after s m false a))
     exact (CoinTable.ignore _ _).trans law
 | inl r=>
   by_cases inc:r∈E
   · cases seen:s.cache r with
     | some x=>simp only [one,SaltAccount.step,if_pos inc,seen,drawBoth,construct_pure]
     | none=>
       simp only [one,SaltAccount.step,if_pos inc,seen,map_eq_bind_pure_comp,Function.comp_def,draw_bind,drawBoth,construct_pure]
       rfl
   · simp only [one,SaltAccount.step,if_neg inc,drawBoth,construct_pure]

theorem play_law {A:Type}(E:Finset Query)(p:OracleComp AtomicSpec A)(s:SaltAccount.State):
 𝒮[drawBoth (play E p s)]=𝒮[AdaptiveBalance.play (SaltAccount.step E) p s]:=by
 induction p using OracleComp.inductionOn generalizing s with
 | pure x=>rfl
 | query_bind q tail ih=>
   simp only [play,AdaptiveBalance.play,construct_query_bind,draw_bind]
   calc
    _ = 𝒮[SaltAccount.step E q s >>= fun o=>drawBoth (join o <$> play E (tail o.result) o.state)] :=draw_one E q s _
    _ = _ :=by
      apply evalSPMF_bind_congr' _
      intro o
      rw [map_eq_bind_pure_comp,draw_bind]
      change 𝒮[drawBoth (play E (tail o.result) o.state) >>=fun v=>pure (join o v)]=
       𝒮[join o <$> AdaptiveBalance.play (SaltAccount.step E) (tail o.result) o.state]
      rw [evalSPMF_bind,ih,←evalSPMF_bind,map_eq_bind_pure_comp];rfl
#print axioms play_law
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgTape
