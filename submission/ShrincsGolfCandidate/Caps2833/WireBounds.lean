import ShrincsGolfCandidate.Caps2833.WireFields

set_option Elab.async false

namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option exponentiation.threshold 24000
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem widths_volume : volume widths 10 = 2^(8*2833) := by decide +kernel
theorem tail_volume (r : Bool) : volume (tailRad r) 38 ≤ 2^587 := by cases r <;> decide +kernel
theorem block_volume : radix^36 ≤ 2^545 := by decide +kernel

theorem bucket_pos (r : Bool) (i : Nat) (h : i<4) : 0<bucket r i := by
  interval_cases i <;> cases r <;> decide
theorem quotient_room (r : Bool) (i : Nat) (h : i<4) : qCap r i ≤ quotientBase * qHigh r i := by
  interval_cases i <;> cases r <;> decide +kernel

theorem hi_bound {r : Bool} {m : Material} (h : Valid r m) (i : Nat) (hi' : i<173) : hi m i<radix := by
  cases i with
  | zero =>
    exact (Nat.div_lt_iff_lt_mul (by decide : 0<2*nodeBase)).2 h.2.2.1
  | succ i =>
    have hfin : i<172 := by omega
    have p : 0<nodeFactor i*nodeBase := by unfold nodeFactor; split <;> decide
    change atN m.nodes i / (nodeFactor i*nodeBase) < radix
    rw [atN, dif_pos hfin]
    exact (Nat.div_lt_iff_lt_mul p).2 (h.1 ⟨i,hfin⟩)

theorem tail_bound {r : Bool} {m : Material} (h : Valid r m) (i : Nat) (hin : i<38) :
    tailValue r m i < tailRad r i := by
  by_cases a : i<29
  · simpa only [tailValue,tailRad,if_pos a] using hi_bound h (144+i) (by omega)
  by_cases b : i<33
  · have hc : i-29<4 := by omega
    simp only [tailValue,tailRad,if_neg a,if_pos b,atN,dif_pos hc]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0<quotientBase)).2
      ((h.2.1 ⟨i-29,hc⟩).trans_le (by simpa only [Nat.mul_comm] using quotient_room r (i-29) hc))
  by_cases c : i<37
  · simp only [tailValue,tailRad,if_neg a,if_neg b,if_pos c]
    exact Nat.mod_lt _ (bucket_pos _ _ (by omega))
  simp only [tailValue, tailRad,if_neg a,if_neg b,if_neg c]
  exact Simplex.counter_rank_bound _ _ _ _ h.2.2.2

theorem block_bound {r : Bool} {m : Material} (h : Valid r m) (g : Nat) (hg : g<4) : block m g < 2^545 := by
  have b := pack_bound (n:=36) (fun _=>radix) (fun j=>hi m (36*g+j))
    (fun j hj => hi_bound h _ (by omega))
  rw [volume_const] at b
  exact b.trans_le block_volume

theorem modpack_bound (b n : Nat) (a : Nat → Nat) (hb : 0<b) :
    pack (fun _=>b) (fun i=>a i%b) n < b^n := by
  simpa only [volume_const] using pack_bound (n:=n) (fun _=>b) (fun i=>a i%b) (fun _ _=>Nat.mod_lt _ hb)

attribute [local irreducible] pack digit

theorem plane_bound {r : Bool} {m : Material} (h : Valid r m) : (i : Nat) → i<10 → plane r m i < widths i
 | 0,_ => modpack_bound nodeBase 172 (atN m.nodes) (by decide)
 | 1,_ => modpack_bound quotientBase 4 (atN m.quotients) (by decide)
 | 2,_ => Nat.mod_lt m.salt (by decide : 0<nodeBase)
 | 3,_ => modpack_bound 2 136 (fun i=>atN m.nodes i/nodeBase) (by decide)
 | 4,_ => Nat.mod_lt (m.salt/nodeBase) (by decide : 0<2)
 | 5,_ => block_bound h 0 (by decide)
 | 6,_ => block_bound h 1 (by decide)
 | 7,_ => block_bound h 2 (by decide)
 | 8,_ => block_bound h 3 (by decide)
 | 9,_ => (pack_bound (n:=38) (tailRad r) (tailValue r m) (tail_bound h)).trans_le (tail_volume r)
 | n+10,hn => by omega

theorem readPlane_encode {r : Bool} {m : Material} (h : Valid r m) (i : Nat) (hi' : i<10) :
    readPlane (encode r m) i = plane r m i := by
  have b := pack_bound (n:=10) widths (plane r m) (plane_bound h)
  rw [widths_volume] at b
  unfold readPlane encode
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b]
  exact digit_pack widths (plane r m) (plane_bound h) hi'
end F5Caps2833.Wire
