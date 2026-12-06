import ShrincsGolfCandidate.Caps2833.Occupancy.FastPacked

set_option Elab.async false
namespace F5Caps2833.Occupancy.FastLoc.FastCell0J10
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private def a:=Replay.row false 10
private def f:=packed false 10
private theorem block0:∀i:Fin 16,f (16*0+i.val)=(a[16*0+i.val]?).getD 0:=by decide +kernel
private theorem block1:∀i:Fin 16,f (16*1+i.val)=(a[16*1+i.val]?).getD 0:=by decide +kernel
private theorem block2:∀i:Fin 16,f (16*2+i.val)=(a[16*2+i.val]?).getD 0:=by decide +kernel
private theorem block3:∀i:Fin 16,f (16*3+i.val)=(a[16*3+i.val]?).getD 0:=by decide +kernel
private theorem block4:∀i:Fin 16,f (16*4+i.val)=(a[16*4+i.val]?).getD 0:=by decide +kernel
private theorem block5:∀i:Fin 16,f (16*5+i.val)=(a[16*5+i.val]?).getD 0:=by decide +kernel
private theorem block6:∀i:Fin 16,f (16*6+i.val)=(a[16*6+i.val]?).getD 0:=by decide +kernel
private theorem block7:∀i:Fin 16,f (16*7+i.val)=(a[16*7+i.val]?).getD 0:=by decide +kernel
private theorem block8:∀i:Fin 16,f (16*8+i.val)=(a[16*8+i.val]?).getD 0:=by decide +kernel
private theorem block9:∀i:Fin 16,f (16*9+i.val)=(a[16*9+i.val]?).getD 0:=by decide +kernel
private theorem block10:∀i:Fin 16,f (16*10+i.val)=(a[16*10+i.val]?).getD 0:=by decide +kernel
private theorem block11:∀i:Fin 16,f (16*11+i.val)=(a[16*11+i.val]?).getD 0:=by decide +kernel
private theorem block12:∀i:Fin 16,f (16*12+i.val)=(a[16*12+i.val]?).getD 0:=by decide +kernel
private theorem little (h:Nat) (lt:h<208): f h=(a[h]?).getD 0:=by
   have hi:h%16<16:=Nat.mod_lt _ (by decide)
   have e:16*(h/16)+h%16=h:=by omega
   have hr:h/16<13:=by omega
   have E:f (16*(h/16)+h%16)=(a[16*(h/16)+h%16]?).getD 0:=by
     interval_cases z:h/16 <;> first | exact block0 ⟨_,hi⟩ | exact block1 ⟨_,hi⟩ | exact block2 ⟨_,hi⟩ | exact block3 ⟨_,hi⟩ | exact block4 ⟨_,hi⟩ | exact block5 ⟨_,hi⟩ | exact block6 ⟨_,hi⟩ | exact block7 ⟨_,hi⟩ | exact block8 ⟨_,hi⟩ | exact block9 ⟨_,hi⟩ | exact block10 ⟨_,hi⟩ | exact block11 ⟨_,hi⟩ | exact block12 ⟨_,hi⟩
   simpa only [e] using E
open private b0_10 from ShrincsGolfCandidate.Caps2833.Occupancy.FastLoc in
private theorem outside (h:Nat) (lo:208≤h):f h=0:=by
    change b0_10 h=0
    unfold b0_10
    obtain ⟨z,hz⟩:∃z:Nat,h/16=z+13:=⟨h/16-13,by omega⟩
    rw [hz]
    rfl
theorem all (i:Nat):f i=(a[i]?).getD 0:=by
  by_cases h:i<208
  · exact little i h
  · have size:a.size≤208:=by decide +kernel
    have lo : a.size ≤ i := by omega
    rw [outside _ (by omega),Array.getElem?_eq_none lo];rfl
end F5Caps2833.Occupancy.FastLoc.FastCell0J10
