-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.R9Record8
import ShrincsGolfCandidate.S54W.R9WindowEighteen
import ShrincsGolfCandidate.S54W.Lane8
import ShrincsGolfCandidate.S54W.R9WindowTwentySeven
import ShrincsGolfCandidate.S54W.Window9
import ShrincsGolfCandidate.S54W.Marginal9

namespace Pair54.Window

-- Earlier loads and load 28 share the revised records and rational prices.
theorem connected8 : Routes8 ∧ Weighted8 ∧ Prices7 ∧ AllBills7 ∧
    TwentyOneEvidence ∧ EighteenEvidence ∧ ThirteenEvidence ∧
    TenEvidence ∧ LowEvidence ∧ Evidence5 ∧ Unchanged7 := by
  obtain ⟨r,w,u,p,b,_⟩ := linked21
  exact ⟨r,w,p,b,u,windowEighteen⟩

end Pair54.Window

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Window
theorem allLoads8 : TwentySevenEvidence ∧ TwentyFourEvidence ∧ TwentyOneEvidence ∧
    Prices7 ∧ AllBills7 ∧ EighteenEvidence ∧ ThirteenEvidence ∧ TenEvidence ∧
    LowEvidence ∧ Evidence5 ∧ Unchanged7 := by
  obtain ⟨a,b,c,p,d,_⟩ := windowTwentySeven
  exact ⟨a,b,c,p,d,windowEighteen⟩
end Pair54.Window

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512
namespace Pair54.Window
open ShrincsGolfCandidate.CodeW Clip Loss
noncomputable section

def coverage9 {U q : Nat} [NeZero U] (z : Draw q × Pth U) : ℚ := X z.1 z.2
def Inputs9 (U q : Nat) [NeZero U] (s : Source) : Prop :=
  Marginal.Inputs (coverage9 (q := q) (U := U)) s ∧
  PairLe U q (units 320 s.raw) ∧
  Counts s.fork (forkShare : Cost U q) ∧
  Counts s.next2 (earlyShare : Cost U q) ∧
  Counts s.next3 (lateShare : Cost U q)

theorem facts9 {U q a b h l : Nat} [NeZero U] {s : Source}
    (hc : clip a b s.sec s.mean h l s.bins = true) (hin : Inputs9 U q s) :
    Facts U q a b s := by
  obtain ⟨hm,tail⟩ := hin
  obtain ⟨h0,h1,h2⟩ := Marginal.marginals (x := coverage9 (q := q) (U := U)) hc (fun z => pathCov_nn U (Set.range z.1) z.2) hm
  rw [umean_prod] at h0 h1 h2
  exact ⟨h0,h1,h2,tail⟩

theorem entry9 {a b : Nat} {ss : List Source} {vs : Table}
    (hk : linked a b ss vs) (i : Nat) (hi : i < vs.length) :
    ∃ s h l p, ss[i]? = some s ∧ vs[i]? = some [h,l,p] := by
  induction i generalizing ss vs with
  | zero =>
    unfold linked at hk
    split at hk
    · simp at hi
    · exact ⟨_,_,_,_,rfl,rfl⟩
    · contradiction
  | succ i ih =>
    unfold linked at hk
    split at hk
    · simp at hi
    · exact ih hk.2 (by simpa using hi)
    · contradiction

def Route9 (U a b : Nat) [NeZero U] (ss : List Source) (vs : Table) : Prop :=
  linked a b ss vs ∧ vs.length = 28 ∧
  ∀ i < 28, ∃ s h l p, ss[i]? = some s ∧ vs[i]? = some [h,l,p] ∧
    (Inputs9 U (i+1) s → SplitLe U (i+1) (units 140 h) (units 165 l) (units 320 p))

theorem route9 {U a b : Nat} [NeZero U] {ss : List Source} {vs : Table}
    (hk : linked a b ss vs) (hlen : vs.length = 28) : Route9 U a b ss vs := by
  refine ⟨hk,hlen,?_⟩
  intro i hi
  obtain ⟨s,h,l,p,hs,hv⟩ := entry9 hk i (by rwa [hlen])
  refine ⟨s,h,l,p,hs,hv,?_⟩
  intro hin
  exact route_bound (U := U) hk i s h l p hs hv (facts9 (linked_at hk hs hv).1 hin)

def Routes9 : Prop :=
  Route9 64 3110333757880712215973914390876313878528 85189402003117299541399733506074419403076171875 src2New (dataNew.getD 2 []) ∧
  Route9 32 3110333757880712215973914390876313878528 141982336671862165902332889176790699005126953125 src1New (dataNew.getD 1 []) ∧
  Route9 16 3110333757880712215973914390876313878528 236637227786436943170554815294651165008544921875 src0New (dataNew.getD 0 [])
theorem routes9 : Routes9 :=
  ⟨route9 link2New (by decide +kernel), route9 link1New (by decide +kernel),
   route9 link0New (by decide +kernel)⟩

theorem complete9 : Routes9 ∧ Values9 ∧ Routes8 ∧ Weighted8 ∧
    TwentySevenEvidence ∧ TwentyFourEvidence ∧ TwentyOneEvidence ∧
    Prices7 ∧ AllBills7 ∧ EighteenEvidence ∧ ThirteenEvidence ∧ TenEvidence ∧
    LowEvidence ∧ Evidence5 ∧ Unchanged7 :=
  ⟨routes9,values9,connected8.1,connected8.2.1,allLoads8⟩
end
end Pair54.Window
