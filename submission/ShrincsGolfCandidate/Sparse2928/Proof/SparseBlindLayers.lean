import ShrincsGolfCandidate.Sparse2928.Proof.SparseBlindRight
namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
set_option maxHeartbeats 350000
set_option maxRecDepth 6000

abbrev Book := Option Acc × List Issued × V3.BlindCore.Record Site

noncomputable def openNext (pos : Position) : Book → Fin 4 → OracleComp (V3.BlindCore.Blind Site) Book
  | (none,hist,r),_ => pure (none,hist,r)
  | (some a,hist,r),l => openRow hist pos l a r

noncomputable def historyStep (h : Hash) (sk : SecretKey) (pos : Position) :
    Option Acc × List Issued → Fin 4 → Option Acc × List Issued
  | (none,hist),_ => (none,hist)
  | (some a,hist),l =>
    (run h (upperSign sk pos l a),nextRows hist pos l
      (run h (search (signQuery pos l a) (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)))

noncomputable def withSnapshot (g : V3.BlindCore.Table Site) (b : Option Acc × List Issued) : Book :=
  (b.1,b.2,snapshot g b.2)

theorem layers_residual (w : V3.SecPlanting.Words Site) (base rawBase : Hash) (agree4 : ∀q,_root_.Sparse2928.tag q=4 → @Eq (BitVec 256) (base q) (rawBase q)) (sk : SecretKey)
    (pos : Position) (ls : List (Fin 4)) (b : Option Acc × List Issued) (bad : Bool) :
    let g:=lowTable w
    let h:=plantRef (Frames.seed sk) w base
    let final:=ls.foldl (historyStep h sk pos) b
    (simulateQ (V3.BlindCore.fixedMonitor g rawBase) (ls.foldlM (openNext pos) (withSnapshot g b))).run
      (snapshot g b.2,bad)=pure (withSnapshot g final,snapshot g final.2,bad) := by
  induction ls generalizing b with
  | nil=>rfl
  | cons l ls ih=>
    rcases b with ⟨a,hist⟩
    cases a with
    | none=>
      simpa only [List.foldlM_cons,List.foldl_cons,withSnapshot,openNext,historyStep,pure_bind] using ih (none,hist)
    | some a=>
      let h:=plantRef (Frames.seed sk) w base
      let g:=lowTable w
      let b':=historyStep h sk pos (some a,hist) l
      have one:=openRow_residual w base rawBase agree4 sk hist pos l a bad
      change (simulateQ (V3.BlindCore.fixedMonitor g rawBase)
        (openRow hist pos l a (snapshot g hist))).run (snapshot g hist,bad)=
        pure (withSnapshot g b',snapshot g b'.2,bad) at one
      change (simulateQ (V3.BlindCore.fixedMonitor g rawBase)
        (openRow hist pos l a (snapshot g hist) >>= _)).run (snapshot g hist,bad)=_
      simp only [simulateQ_bind,StateT.run_bind,one,pure_bind]
      exact ih b'

theorem layers_fixed (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey)
    (pos : Position) (ls : List (Fin 4)) (b : Option Acc × List Issued) (bad : Bool) :
    let g:=lowTable w
    let h:=plantRef (Frames.seed sk) w base
    let final:=ls.foldl (historyStep h sk pos) b
    (simulateQ (V3.BlindCore.fixedMonitor g base) (ls.foldlM (openNext pos) (withSnapshot g b))).run
      (snapshot g b.2,bad)=pure (withSnapshot g final,snapshot g final.2,bad) :=
  layers_residual w base base (fun _ _=>rfl) sk pos ls b bad

theorem history_acc (h : Hash) (sk : SecretKey) (pos : Position) (ls : List (Fin 4)) (b : Option Acc × List Issued) :
    (ls.foldl (historyStep h sk pos) b).1=run h (ls.foldlM (step sk pos) b.1) := by
  induction ls generalizing b with
  | nil=>rfl
  | cons l ls ih=>
    rcases b with ⟨a,hist⟩
    simp only [List.foldl_cons,List.foldlM_cons,run,evalWithAnswerFn_bind]
    rw [ih]
    cases a <;> rfl

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.layers_fixed
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.history_acc
