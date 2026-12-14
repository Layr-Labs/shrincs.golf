import ShrincsGolfCandidate.Match.UnsentMixedChecks
import ShrincsGolfCandidate.Match.UnsentFtsChecks

/-! The four roots have width six and capacity 8758. Keep the integer
reductions separate from the model. `root_checked` in Unsent60Cost relates
this specialization to `sparseTest` by definitional equality, including the
two exponential bounds and each price from `params`. -/

namespace Next60.Cost.Fraction.RootChecks
open ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

private def chance (e0 e1 s : ℕ) :=
  fn ((s+1)/2) fun n => fn (s/2) fun m => cond (Nat.blt 0 m && Nat.ble n 8191)
    (fn (pwU e1 39 (n * (m * m))) fun k =>
      fn (S + (k-S) * (64+m-1) / (64*m) + 1) fun a =>
        up (pwU e0 26 (n*m)) a / W + 1) W

private def value (f g : ℕ → ℕ) (s : ℕ) :=
  up (up (pwU rate 15 s) (f ((s+1)/2))) (g (s/2))

private def samples (f g step : ℕ → ℕ) (n : ℕ) : ℕ → Pl :=
  Nat.rec (motive := fun _ => ℕ → Pl) (fun _ => .nil)
    (fun _ ih s => cond (Nat.ble s (2*8758))
      (fn (value f g s) fun x => .cons s x (fn (s+1+step s) ih)) .nil) n

def check (f g step : ℕ → ℕ) (n e0 e1 price : ℕ) :=
  Nat.ble (run (chance e0 e1) (value f g (2*8758)) (samples f g step n 2) W 0) (price * W)

def step (s : ℕ) := cond (Nat.blt s 600) 11
  (cond (Nat.blt s 8000) (2+s/580) 39)

mutual
  theorem ht1 : check faceU9 faceU16 step 1146
      18446739194329670047 18446744073750852539 20468171490734878548 = true := by decide +kernel
  theorem f4 : check faceF faceF stepF 925
      18446739194329670047 18446744073750852539 19703156338222076103 = true := by decide +kernel
  theorem f5 : check faceF5 faceF5 step 1146
      18446739194329670047 18446744073750852539 19895472003593284376 = true := by decide +kernel
  theorem f6 : check faceF6 faceF6 step 1146
      18446739194329670047 18446744073750852539 20416291131729656239 = true := by decide +kernel
end

end
end Next60.Cost.Fraction.RootChecks
