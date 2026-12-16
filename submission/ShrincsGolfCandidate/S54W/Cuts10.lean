-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Raw10
import ShrincsGolfCandidate.S54W.Complete9
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 512
namespace Pair54.Row
open Window P512K
noncomputable section

def chooseCut (S : P512S.St) (c w : Ck) (A : Ls0) (i : Nat) : Cut :=
  if i = 0 then ⟨S,c,Split.Lcr,A,Groups.Lgr1,8,1⟩
  else if i = 1 then ⟨S,w,Wide.Lcr,Wide.L0r,Groups.Lgr1,16,1⟩
  else ⟨S,w,Wide.Lcr,Wide.L0r,Wide.Lgr2,16,2⟩

def selected : Nat → Nat → Cut
  | 2 => chooseCut PDW.A91R2.S0 Split.Test2.c Wide.Test2.c Split.Test2.L0r
  | 3 => chooseCut PDW.A91R3.S0 Split.Test3.c Wide.Test3.c Split.Test3.L0r
  | 4 => chooseCut PDW.A91R4.S0 Split.Test4.c Wide.Test4.c Split.Test4.L0r
  | 5 => chooseCut PDW.A91R5.S0 Split.Test5.c Wide.Test5.c Split.Test5.L0r
  | 6 => chooseCut PDW.A91R6.S0 Split.Test6.c Wide.Test6.c Split.Test6.L0r
  | 7 => chooseCut PDW.A91R7.S0 Split.Test7.c Wide.Test7.c Split.Test7.L0r
  | 8 => chooseCut PDW.A91R8.S0 Split.Test8.c Wide.Test8.c Split.Test8.L0r
  | 9 => chooseCut PDW.A91R9.S0 Split.Test9.c Wide.Test9.c Split.Test9.L0r
  | 10 => chooseCut PDW.A91R10.S0 Split.Test10.c Wide.Test10.c Split.Test10.L0r
  | 11 => chooseCut PDW.A91R11.S0 Split.Test11.c Wide.Test11.c Split.Test11.L0r
  | 12 => chooseCut PDW.A91R12.S0 Split.Test12.c Wide.Test12.c Split.Test12.L0r
  | 13 => chooseCut PDW.A91R13.S0 Split.Test13.c Wide.Test13.c Split.Test13.L0r
  | 14 => chooseCut PDW.A91R14.S0 Split.Test14.c Wide.Test14.c Split.Test14.L0r
  | 15 => chooseCut PDW.A91R15.S0 Split.Test15.c Wide.Test15.c Split.Test15.L0r
  | 16 => chooseCut PDW.A91R16.S0 Split.Test16.c Wide.Test16.c Split.Test16.L0r
  | 17 => chooseCut PDW.A91R17.S0 Split.Test17.c Wide.Test17.c Split.Test17.L0r
  | 18 => chooseCut PDW.A91R18.S0 Split.Test18.c Wide.Test18.c Split.Test18.L0r
  | 19 => chooseCut PDW.A91R19.S0 Split.Test19.c Wide.Test19.c Split.Test19.L0r
  | 20 => chooseCut PDW.A91R20.S0 Split.Test20.c Wide.Test20.c Split.Test20.L0r
  | 21 => chooseCut PDW.A91R21.S0 Split.Test21.c Wide.Test21.c Split.Test21.L0r
  | 22 => chooseCut PDW.A91R22.S0 Split.Test22.c Wide.Test22.c Split.Test22.L0r
  | 23 => chooseCut PDW.A91R23.S0 Split.Test23.c Wide.Test23.c Split.Test23.L0r
  | 24 => chooseCut PDW.A91R24.S0 Split.Test24.c Wide.Test24.c Split.Test24.L0r
  | 25 => chooseCut PDW.A91R25.S0 Split.Test25.c Wide.Test25.c Split.Test25.L0r
  | 26 => chooseCut PDW.A91R26.S0 Split.Test26.c Wide.Test26.c Split.Test26.L0r
  | 27 => chooseCut PDW.A91R27.S0 Split.Test27.c Wide.Test27.c Split.Test27.L0r
  | 28 => chooseCut PDW.A91R28.S0 Split.Test28.c Wide.Test28.c Split.L0r
  | _ => chooseCut PDW.A91R2.S0 Split.Test2.c Wide.Test2.c Split.Test2.L0r

def Triple (q : Nat) : Prop :=
  Checked q (source7 0 q).raw (selected q 0) ∧
  Checked q (source7 1 q).raw (selected q 1) ∧
  Checked q (source7 2 q).raw (selected q 2)

theorem triple2 : Triple 2 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw2
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple3 : Triple 3 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw3
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple4 : Triple 4 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw4
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple5 : Triple 5 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw5
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple6 : Triple 6 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw6
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple7 : Triple 7 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw7
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple8 : Triple 8 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw8
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple9 : Triple 9 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw9
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple10 : Triple 10 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw10
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple11 : Triple 11 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw11
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple12 : Triple 12 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw12
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple13 : Triple 13 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw13
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple14 : Triple 14 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw14
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple15 : Triple 15 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw15
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple16 : Triple 16 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw16
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple17 : Triple 17 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw17
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple18 : Triple 18 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw18
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple19 : Triple 19 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw19
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple20 : Triple 20 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw20
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple21 : Triple 21 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw21
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple22 : Triple 22 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw22
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple23 : Triple 23 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw23
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple24 : Triple 24 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw24
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple25 : Triple 25 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw25
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple26 : Triple 26 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw26
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple27 : Triple 27 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw27
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem triple28 : Triple 28 := by
  obtain ⟨w,c,e,v,t,x,y,z⟩ := hRaw28
  exact ⟨⟨c,e,t,Or.inl rfl,le_rfl,x⟩,⟨w,e,v,Or.inr rfl,le_rfl,y⟩,
    ⟨w,e,v,Or.inr rfl,one_le_two,z⟩⟩

theorem cuts {q i : Nat} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) :
    Checked q (source7 i q).raw (selected q i) := by
  have t : Triple q := by
    interval_cases q
    · exact triple2
    · exact triple3
    · exact triple4
    · exact triple5
    · exact triple6
    · exact triple7
    · exact triple8
    · exact triple9
    · exact triple10
    · exact triple11
    · exact triple12
    · exact triple13
    · exact triple14
    · exact triple15
    · exact triple16
    · exact triple17
    · exact triple18
    · exact triple19
    · exact triple20
    · exact triple21
    · exact triple22
    · exact triple23
    · exact triple24
    · exact triple25
    · exact triple26
    · exact triple27
    · exact triple28
  interval_cases i
  · exact t.1
  · exact t.2.1
  · exact t.2.2

theorem all_raw {U q i : Nat} (lo : 1 ≤ q) (hi : q ≤ 28) (route : i < 3)
    (law : 2 ≤ q → Laws U q (selected q i)) :
    PairLe U q (Loss.units 320 (source7 i q).raw) := by
  rcases Nat.eq_or_lt_of_le lo with e|lt
  · subst q
    exact le_trans (one U) (by unfold Loss.units; positivity)
  exact raw_bound hi (cuts lt hi route) (law lt)
end
end Pair54.Row
