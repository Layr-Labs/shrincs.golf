import ShrincsGolfCandidate.Caps2833.WireBounds

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option maxHeartbeats 300000

def rawQMax : Bool → Nat → Nat × Nat
  | false,0 => (4445819713041970756,255242558743905)
  | false,1 => (7564859775945798763,234415209010289)
  | false,_ => (13956266107658662207,189972046406340)
  | true,0 => (9467197990252649773,197690007489658)
  | true,1 => (3023360918481274744,220337072786803)
  | true,2 => (5011384738599386559,181816053795430)
  | true,_ => (4392421762903616229,206783321144830)

theorem exact_qmax (r : Bool) (i : Nat) (hi : i<4) :
    rawQMax r i = (qCap r i%2^64,qCap r i/2^64) := by
  interval_cases i <;> cases r <;> decide +kernel

theorem reject_qmax (r : Bool) (i : Fin 4) (q : Nat) :
    ((rawQMax r i.val).2<q/2^64 ∨ (q/2^64=(rawQMax r i.val).2 ∧ (rawQMax r i.val).1≤q%2^64))
      ↔ qCap r i.val≤q := by
  rw [exact_qmax _ _ i.isLt]
  simp only
  omega

theorem quotient_envelope (r : Bool) (i : Nat) (hi : i<4) :
    qCap r i*divisor r i≤2^128 := by
  interval_cases i <;> cases r <;> decide +kernel

theorem reconstructed_room {r : Bool} {raw : Raw} {m : Material} (hd : decode r raw=some m)
    (i : Fin 4) (carry : Nat) (hc : carry<divisor r i.val) :
    m.quotients i*divisor r i.val+carry<2^128 := by
  have H := Nat.mul_le_mul_right (divisor r i.val) (valid_decode hd |>.2.1 i)
  rw [Nat.succ_mul] at H
  have E := quotient_envelope r i.val i.isLt
  omega

theorem between {n b c : Nat} (hb : b>0) : n/b<c ↔ n<b*c := by
  rw [Nat.div_lt_iff_lt_mul hb, Nat.mul_comm c b]

def consume (rad : Nat → Nat) : Nat → Nat → Nat
 | 0,v => v
 | n+1,v => consume (fun j=>rad (j+1)) n (v/rad 0)

theorem consume_formula (rad : Nat→Nat) (n v : Nat) : consume rad n v=v/volume rad n := by
  induction n generalizing rad v with
  | zero => simp [consume,volume]
  | succ k ih => rw [consume,ih,volume,Nat.div_div_eq_div_mul]

theorem volume_pos (rad : Nat→Nat) (n : Nat) (hr : ∀ i<n,0<rad i) : 0<volume rad n := by
  induction n generalizing rad with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (hr 0 (by omega)) (ih _ (fun j hj=>hr (j+1) (by omega)))

theorem overflow_test (v : Nat) (rad : Nat → Nat) (n : Nat) (hr : ∀ i<n,0<rad i) :
    (consume rad n v=0 ↔ v<volume rad n) := by
  rw [consume_formula];have h := volume_pos _ _ hr
  constructor
  · intro hv
    have z : v/volume rad n<1 := by omega
    simpa only [Nat.one_mul] using (Nat.div_lt_iff_lt_mul h).1 z
  · exact Nat.div_eq_of_lt
end F5Caps2833.Wire
