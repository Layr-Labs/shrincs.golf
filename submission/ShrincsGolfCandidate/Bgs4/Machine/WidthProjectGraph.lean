import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectRows
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthProject
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
/-- One prefix yields the same ambient state with only x5/PC modified. -/
def Route (im : Image) (s : MachineState) (pc target : Word) (cap : Nat) : Prop :=
  ∀ x, ∃ k y, k≤cap ∧ Steps im (mark s pc x) k k (mark s target y)
theorem route_done (im : Image) (s : MachineState) (pc : Word) : Route im s pc pc 0 :=
  fun x => ⟨0,x,Nat.le_refl _,Steps.refl _⟩
theorem route_next {im : Image} {s : MachineState} {p a b c yes no : Word} {top : Bool → Word} {m n : Nat}
    (ready : accessValid (s.getReg .x10) 8=true) (code : TestCode im p a b c yes no)
    (dy dn : Bool) (hyes : Route im s yes (top dy) m) (hno : Route im s no (top dn) n) :
    Route im s p (top (if testValue (s.getMem (s.getReg .x10)) a b c=0 then dy else dn)) (6+max m n) := by
  intro x
  obtain ⟨k,hk,first⟩ := row im p a b c yes no code s ready x
  by_cases he : testValue (s.getMem (s.getReg .x10)) a b c=0
  · rw [if_pos he] at first ⊢
    obtain ⟨k',y,hs,next⟩ := hyes _
    exact ⟨_,y,by omega,first.trans next⟩
  · rw [if_neg he] at first ⊢
    obtain ⟨k',y,hs,next⟩ := hno _
    exact ⟨_,y,by omega,first.trans next⟩
def d_wide (_ : Word) := false
def d_narrow (_ : Word) := true
private theorem route_wide (j : Fin 5) (s : MachineState) (_ : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 604) (leafPc j (d_wide (s.getMem (s.getReg .x10)))) 0 := route_done image s (loc j 604)
private theorem route_narrow (j : Fin 5) (s : MachineState) (_ : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 616) (leafPc j (d_narrow (s.getMem (s.getReg .x10)))) 0 := route_done image s (loc j 616)
def d_modd (w : Word) : Bool := if testValue w 28 1 1=0 then d_narrow w else d_wide w
theorem route_modd (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 580) (leafPc j (d_modd (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (code_modd j) _ _ (route_narrow j s ready) (route_wide j s ready)
def d_mtop (w : Word) : Bool := if testValue w 28 31 5=0 then d_wide w else d_modd w
theorem route_mtop (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 556) (leafPc j (d_mtop (s.getMem (s.getReg .x10)))) 12 :=
  route_next (top := leafPc j) ready (code_mtop j) _ _ (route_wide j s ready) (route_modd j s ready)
def d_bnode (w : Word) : Bool := if testValue w 28 1 0=0 then d_narrow w else d_wide w
theorem route_bnode (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 532) (leafPc j (d_bnode (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (code_bnode j) _ _ (route_narrow j s ready) (route_wide j s ready)
def d_geven (w : Word) : Bool := if testValue w 33 1 0=0 then d_narrow w else d_wide w
theorem route_geven (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 508) (leafPc j (d_geven (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (code_geven j) _ _ (route_narrow j s ready) (route_wide j s ready)
def d_godd (w : Word) : Bool := if testValue w 33 1 1=0 then d_narrow w else d_wide w
theorem route_godd (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 484) (leafPc j (d_godd (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (code_godd j) _ _ (route_narrow j s ready) (route_wide j s ready)
def d_g6 (w : Word) : Bool := if testValue w 28 31 6=0 then d_godd w else d_geven w
theorem route_g6 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 460) (leafPc j (d_g6 (s.getMem (s.getReg .x10)))) 12 :=
  route_next (top := leafPc j) ready (code_g6 j) _ _ (route_godd j s ready) (route_geven j s ready)
def d_g3 (w : Word) : Bool := if testValue w 28 31 3=0 then d_godd w else d_g6 w
theorem route_g3 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 436) (leafPc j (d_g3 (s.getMem (s.getReg .x10)))) 18 :=
  route_next (top := leafPc j) ready (code_g3 j) _ _ (route_godd j s ready) (route_g6 j s ready)
def d_g1 (w : Word) : Bool := if testValue w 28 31 1=0 then d_godd w else d_g3 w
theorem route_g1 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 412) (leafPc j (d_g1 (s.getMem (s.getReg .x10)))) 24 :=
  route_next (top := leafPc j) ready (code_g1 j) _ _ (route_godd j s ready) (route_g3 j s ready)
def d_h9 (w : Word) : Bool := if testValue w 28 31 9=0 then d_wide w else d_narrow w
theorem route_h9 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 388) (leafPc j (d_h9 (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (code_h9 j) _ _ (route_wide j s ready) (route_narrow j s ready)
def d_h7 (w : Word) : Bool := if testValue w 28 31 7=0 then d_wide w else d_narrow w
theorem route_h7 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 364) (leafPc j (d_h7 (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (code_h7 j) _ _ (route_wide j s ready) (route_narrow j s ready)
def d_hl3 (w : Word) : Bool := if testValue w 12 15 3=0 then d_h7 w else d_h9 w
theorem route_hl3 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 340) (leafPc j (d_hl3 (s.getMem (s.getReg .x10)))) 12 :=
  route_next (top := leafPc j) ready (code_hl3 j) _ _ (route_h7 j s ready) (route_h9 j s ready)
def d_h_odd (w : Word) : Bool := if testValue w 28 1 1=0 then d_hl3 w else d_wide w
theorem route_h_odd (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 316) (leafPc j (d_h_odd (s.getMem (s.getReg .x10)))) 18 :=
  route_next (top := leafPc j) ready (code_h_odd j) _ _ (route_hl3 j s ready) (route_wide j s ready)
def d_f65 (w : Word) : Bool := if testValue w 33 127 65=0 then d_wide w else d_narrow w
theorem route_f65 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 292) (leafPc j (d_f65 (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (code_f65 j) _ _ (route_wide j s ready) (route_narrow j s ready)
def d_f35 (w : Word) : Bool := if testValue w 33 127 35=0 then d_wide w else d_narrow w
theorem route_f35 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 268) (leafPc j (d_f35 (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (code_f35 j) _ _ (route_wide j s ready) (route_narrow j s ready)
def d_fl2 (w : Word) : Bool := if testValue w 12 15 2=0 then d_f65 w else d_narrow w
theorem route_fl2 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 244) (leafPc j (d_fl2 (s.getMem (s.getReg .x10)))) 12 :=
  route_next (top := leafPc j) ready (code_fl2 j) _ _ (route_f65 j s ready) (route_narrow j s ready)
def d_fl1 (w : Word) : Bool := if testValue w 12 15 1=0 then d_f35 w else d_fl2 w
theorem route_fl1 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 220) (leafPc j (d_fl1 (s.getMem (s.getReg .x10)))) 18 :=
  route_next (top := leafPc j) ready (code_fl1 j) _ _ (route_f35 j s ready) (route_fl2 j s ready)
def d_fl0 (w : Word) : Bool := if testValue w 12 15 0=0 then d_f35 w else d_fl1 w
theorem route_fl0 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 196) (leafPc j (d_fl0 (s.getMem (s.getReg .x10)))) 24 :=
  route_next (top := leafPc j) ready (code_fl0 j) _ _ (route_f35 j s ready) (route_fl1 j s ready)
def d_f_odd (w : Word) : Bool := if testValue w 33 1 1=0 then d_fl0 w else d_wide w
theorem route_f_odd (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 172) (leafPc j (d_f_odd (s.getMem (s.getReg .x10)))) 30 :=
  route_next (top := leafPc j) ready (code_f_odd j) _ _ (route_fl0 j s ready) (route_wide j s ready)
def d_kind6 (w : Word) : Bool := if testValue w 8 15 6=0 then d_mtop w else d_wide w
theorem route_kind6 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 148) (leafPc j (d_kind6 (s.getMem (s.getReg .x10)))) 18 :=
  route_next (top := leafPc j) ready (code_kind6 j) _ _ (route_mtop j s ready) (route_wide j s ready)
def d_kind5 (w : Word) : Bool := if testValue w 8 15 5=0 then d_bnode w else d_kind6 w
theorem route_kind5 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 124) (leafPc j (d_kind5 (s.getMem (s.getReg .x10)))) 24 :=
  route_next (top := leafPc j) ready (code_kind5 j) _ _ (route_bnode j s ready) (route_kind6 j s ready)
def d_kind3 (w : Word) : Bool := if testValue w 8 15 3=0 then d_g1 w else d_kind5 w
theorem route_kind3 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 100) (leafPc j (d_kind3 (s.getMem (s.getReg .x10)))) 30 :=
  route_next (top := leafPc j) ready (code_kind3 j) _ _ (route_g1 j s ready) (route_kind5 j s ready)
def d_kind2 (w : Word) : Bool := if testValue w 8 15 2=0 then d_h_odd w else d_kind3 w
theorem route_kind2 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 76) (leafPc j (d_kind2 (s.getMem (s.getReg .x10)))) 36 :=
  route_next (top := leafPc j) ready (code_kind2 j) _ _ (route_h_odd j s ready) (route_kind3 j s ready)
def d_kind1 (w : Word) : Bool := if testValue w 8 15 1=0 then d_narrow w else d_kind2 w
theorem route_kind1 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 52) (leafPc j (d_kind1 (s.getMem (s.getReg .x10)))) 42 :=
  route_next (top := leafPc j) ready (code_kind1 j) _ _ (route_narrow j s ready) (route_kind2 j s ready)
def d_kind0 (w : Word) : Bool := if testValue w 8 15 0=0 then d_f_odd w else d_kind1 w
theorem route_kind0 (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 28) (leafPc j (d_kind0 (s.getMem (s.getReg .x10)))) 48 :=
  route_next (top := leafPc j) ready (code_kind0 j) _ _ (route_f_odd j s ready) (route_kind1 j s ready)
def d_tag (w : Word) : Bool := if testValue w 0 255 0=0 then d_kind0 w else d_wide w
theorem route_tag (j : Fin 5) (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route image s (loc j 4) (leafPc j (d_tag (s.getMem (s.getReg .x10)))) 54 :=
  route_next (top := leafPc j) ready (code_tag j) _ _ (route_kind0 j s ready) (route_wide j s ready)
end ShrincsGolfCandidate.Bgs4.Machine.WidthProject
