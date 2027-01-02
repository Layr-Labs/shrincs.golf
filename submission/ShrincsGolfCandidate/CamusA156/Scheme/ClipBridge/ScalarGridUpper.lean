-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.TimersLedger
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1650000
set_option maxRecDepth 7200
section
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
variable {x y : Nat}
def read (x : Nat):=(x : Rat) * unit scale
def table (q : Nat) : Table:=fun i m w=>read (cell q i m w)
def column (g : Page) : Column:=fun s n=>read (entry (g s) n)
theorem round_up (x d : Nat) (v : 0 < d) : x ≤ ceiling x d * d:=by
 have h:=Nat.div_add_mod (x+d-1) d
 have k:=Nat.mod_lt (x+d-1) v
 rw [ceiling,Nat.mul_comm]
 omega
theorem read_nn (x : Nat) : 0 ≤ read x :=
 Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (unit_pos (by decide +kernel)))
theorem read_mono (h : x ≤ y) : read x ≤ read y :=
 Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
  (Rat.le_of_lt (unit_pos (by decide +kernel)))
theorem mul_read (x d : Nat) : read (x*d)=read x * d:=by
 rw [read,read,Rat.natCast_mul,Rat.mul_assoc,Rat.mul_comm (d : Rat),← Rat.mul_assoc]
theorem read_mul (x d : Nat) : read (d*x)=d * read x:=by
 rw [read,read,Rat.natCast_mul,Rat.mul_assoc]
theorem read_add (x y : Nat) : read (x+y)=read x + read y:=by
 rw [read,read,read,Rat.natCast_add,Rat.add_mul]
theorem rounded (x d : Nat) (v : 0 < d) : read x * unit d ≤ read (ceiling x d):=by
 have k:=read_mono (round_up x d v)
 rw [mul_read] at k
 apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right k (Rat.le_of_lt (unit_pos v)))
 rw [unit,Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v)),
  Rat.mul_one]
 exact Rat.le_refl
theorem decode (x k : Nat) : read (x*4^k)=read x * 4^k:=by
 rw [mul_read,Rat.natCast_pow]
 rfl
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
def advance (q i : Nat) (f : Layer) : Layer:=fun w=>previous q i (page i f w)
def three (q i : Nat) (r : Row) :=
 advance q i (advance q (i+1) (advance q (i+2) (fun _=>r))) RankCycle.initial
theorem equation (q i : Nat) (v : i < 38) :
  ledger q i=advance q i (ledger q (i+1)):=by
 rw [ledger,show 38-i=38-(i+1)+1 by omega,rows]
 simp only [show 37-(38-(i+1))=i by omega]
 rfl
theorem split_at (q i : Nat) (v : i+2 < 38) (h : i%3=0) :
  ledger q i RankCycle.initial=three q i (ledger q (i+3) RankCycle.initial):=by
 have t : advance q (i+2) (ledger q (i+3)) =
   advance q (i+2) (fun _=>ledger q (i+3) RankCycle.initial):=by
  funext w
  have z : (i+2)%3=2:=by omega
  unfold advance
  congr 1
  funext s
  simp only [page,z,if_true]
 rw [equation _ i (by omega),equation _ (i+1) (by omega),equation _ (i+2) v,t]
 rfl
theorem chain {q i : Nat} {r s : Row} (v : i+2 < 38) (h : i%3=0)
    (a : ledger q (i+3) RankCycle.initial=r) (e : three q i r=s) :
    ledger q i RankCycle.initial=s:=by
  rw [split_at q i v h,a,e]
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
theorem rounded_word (x y z : Nat) (u : x*y ≤ z*word) :
  (x : Rat) * unit word * read y ≤ read z:=by
 apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (show 0 < word by decide +kernel))
 have e:=read_mono u
 rw [read_mul y,mul_read] at e
 rw [Rat.mul_assoc,Rat.mul_assoc (x : Rat),Rat.mul_comm (read y),
  ← Rat.mul_assoc (unit word),unit,Rat.inv_mul_cancel _ (by decide +kernel),Rat.one_mul]
 exact e
theorem extend_word (x y z k : Nat) (u : x*y ≤ z*word) :
  x*(y*4^k) ≤ (z*4^k)*word:=by
 rw [← Nat.mul_assoc,Nat.mul_right_comm z]
 exact Nat.mul_le_mul_right _ u
theorem charged_price (w : Carry) (s : Symbol) (r : Row) (n : Nat) :
  quote false w.a w.b s * entry r n ≤ entry (charged w s r) n * word:=by
 have a : 0 < word:=by decide +kernel
 match n with
 | 0 | 1 | 2 | 3=>exact round_up _ _ a
 | k+4 =>
  apply extend_word
  have h:=round_up (quote false w.a w.b s * entry r 4) word a
  have v : entry r 4=r.e:=by
   change r.e * 4^0=_
   rw [Nat.pow_zero,Nat.mul_one]
  rw [v] at h
  show quote false w.a w.b s * r.e ≤ ceiling (quote false w.a w.b s * entry r 4) word * word
  rwa [v]
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
end
section
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
theorem scale_eq (x : Nat) : x * scale=(x*2^128)*word:=by
 rw [Nat.mul_assoc]
 rfl
theorem by_end (f : Symbol→ Nat) (n : Nat) (e : n ≠ 0) :
  f (ending n) * entry endRow n ≤
   entry (row (fun j=>if j=0 then 0 else f (ending j)*2^128)) n * word:=by
 match n with
 | 0=>exact False.elim (e rfl)
 | 1 | 2 | 3 =>
  simp only [entry,endRow,row,Nat.succ_ne_zero,if_false]
  rw [scale_eq]
  exact Nat.le_refl _
 | k+4 =>
  simp only [entry,endRow,row,Nat.succ_ne_zero,if_false]
  have h : ending (k+4)=ending 4:=by
   rw [ending,ending,if_neg (by omega),if_neg (by decide)]
  rw [h]
  apply extend_word
  rw [scale_eq]
  exact Nat.le_refl _
theorem terminal_price (a s : Symbol) (n : Nat) (e : n ≠ 0) :
  quote true a s (ending n) * entry endRow n ≤ entry (terminal a s) n * word :=
 by_end (quote true a s) n e
theorem final_ledger (q : Nat) (w : Carry) : ledger q 38 w=endRow:=rfl
theorem paid (q i : Nat) (w : Carry) (s : Symbol) (n : Nat) :
   StepValue.after (table q) i w s n ≤
     column (page i (ledger q (i+1)) w) s n:=by
 rw [StepValue.after]
 split
 · exact read_nn _
 next f =>
   rw [column,page,table,cell,RankCycle.output]
   by_cases b : i=37
   · subst i
     rw [if_pos rfl,if_pos rfl,final_ledger]
     exact rounded_word _ _ _ (terminal_price _ _ n (fun e=>f ⟨rfl,e⟩))
   · rw [if_neg b,if_neg b]
     split
     next u =>
       rw [RankCycle.advance,if_neg (by omega),if_neg (by omega)]
       exact rounded_word _ _ _ (charged_price _ _ _ _)
     next =>
       rw [Rat.one_mul]
       exact Rat.le_refl
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
theorem top (r : Row) (m : Nat) : entry r m ≤ rowTop r * 4^m:=by
 have b:=round_up r.b 4 (by decide)
 have c:=round_up r.c 16 (by decide)
 have d:=round_up r.d 64 (by decide)
 have e:=round_up r.e 256 (by decide)
 match m with
 | 0 | 1 | 2 | 3=>simp only [entry,rowTop]; omega
 | k+4 =>
  have v : r.e ≤ rowTop r * 4^4:=by unfold rowTop; omega
  rw [entry,Nat.add_comm k,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ v
theorem maximum {a b c : Nat} : a ≤ max b c ↔ a ≤ b∨a ≤ c:=by omega
theorem dominates (g : Page) (s : Symbol) (h : UniformPower.smallSymbol s) :
   rowTop (g s) ≤ bound g:=by
 obtain ⟨m,u,a⟩:=h
 rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl|rfl|rfl|rfl <;>
   rcases a with rfl|rfl <;> simp [bound,no,yes,RankCycle.empty,maximum]
theorem enough (g : Page) : UniformPower.enclosed (column g) (read (bound g)):=by
 intro s a m
 have e:=read_mono (Nat.le_trans (top (g s) m)
  (Nat.mul_le_mul_right _ (dominates g s a)))
 rwa [decode] at e
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
theorem table_good (q : Nat) : good (table q):=fun _ _ _=>read_nn _
theorem terminal_ge (q m : Nat) (w : Carry) : 1 ≤ table q 38 m w:=by
 rw [table,cell,final_ledger]
 have d : 1 ≤ read scale:=by decide +kernel
 apply Rat.le_trans d
 apply read_mono
 match m with
 | 0 | 1 | 2 | 3=>exact Nat.le_refl _
 | k+4=>exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
theorem result :
  ∀ (q : Nat),good (table q)∧(∀ m w,1 ≤ table q 38 m w) ∧
   ∀ (i : Nat) (w : Carry),
    let g:=page i (ledger q (i+1)) w
    (∀ s n,StepValue.after (table q) i w s n ≤ column g s n) ∧
     UniformPower.enclosed (column g) (read (bound g)) :=
 fun q=>⟨table_good q,terminal_ge q,fun i w=>⟨paid q i w,enough _⟩⟩
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
end
section
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
def multiplier (i m h : Nat):=bits i ^ h * 2^(45-m-14*h)
def net (x : Nat):=read x * unit block
theorem common_multiplier :
  ∀ (m h : Fin 4) (b : Bool),
   (3:Rat) * 2^20 * (↑((if b then 5 else 4 : Nat)^h.val * 2^(45-m.val-14*h.val)) : Rat) *
    unit block =
   (unit 2)^m.val * (basic * (5/4 : Rat)^b.toNat)^h.val:=by decide +kernel
theorem common (i m h : Nat) (u : m ≤ 3) (v : h ≤ 3) :
  (3:Rat) * 2^20 * (multiplier i m h : Rat) * unit block =
   (unit 2)^m * (unitCost i)^h :=
 common_multiplier ⟨m,by omega⟩ ⟨h,by omega⟩ (Journal.window i)
theorem extra_power :
  ∀ d : Fin 5,(↑(33^d.val * 32^(4-d.val) : Nat) : Rat)=beta^d.val * 2^20 :=
 by decide +kernel
theorem left_eq (i k : Nat) (v : k ≤ 4) :
   ((↑(left i ^ k * 32^(4-k)) : Rat))=(beta^depart i)^k * 2^20:=by
 have e : depart i=if i+11 < 38 then 1 else 0:=by
   simp only [depart,debt,credit]
   grind
 rw [e,left]
 split
 · rw [Rat.pow_succ beta,Rat.pow_zero,Rat.one_mul]
   exact extra_power ⟨k,by omega⟩
 · rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
     decide +kernel
theorem far_eq (i : Nat) : (far i : Rat)=beta^serve i * 2^20:=by
 have e : serve i ≤ 4:=by simp only [serve,debt,credit]; grind
 exact extra_power ⟨serve i,by omega⟩
theorem bit_eq (m : Nat) :
   (↑(if m=0 then 6 else 4 : Nat) : Rat)=3 * (1 + StepValue.rebate m false):=by
 by_cases v : m=0
 · subst m; decide +kernel
 · simp only [StepValue.rebate,v,Bool.false_eq_true,if_false]; decide +kernel
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
variable {m h l : Nat}
local instance dgoMulA : Std.Associative (α:=Rat) (· * ·):=⟨Rat.mul_assoc⟩
local instance dgoMulC : Std.Commutative (α:=Rat) (· * ·):=⟨Rat.mul_comm⟩
local instance dgoAddA : Std.Associative (α:=Rat) (· + ·):=⟨Rat.add_assoc⟩
local instance dgoAddC : Std.Commutative (α:=Rat) (· + ·):=⟨Rat.add_comm⟩
def piece (g : Page) (i m h l : Nat) :=
 if m=0 then 0 else weighted g i m h l
theorem net_zero : net 0=0:=by decide +kernel
theorem normalized (i m h l : Nat) (v : m ≤ 3) (d : h ≤ 3) :
  amount i m l h =
  3 * (2:Rat)^20 * (multiplier i m h : Rat) * unit block * (beta^depart i)^(m-l):=by
 rw [common _ _ _ v d,amount]
 ac_rfl
theorem piece_eq (g : Page) (i : Nat) (v : m ≤ 3) (d : h ≤ 3) :
   net (piece g i m h l * multiplier i m h) =
     (select m l : Rat) * (amount i m l h * StepValue.primary (column g) m l h):=by
 rw [piece,StepValue.primary]
 by_cases b : m=0
 · rw [if_pos b,if_pos b,Nat.zero_mul,net_zero,Rat.mul_zero,Rat.mul_zero]
 rw [if_neg b,if_neg b,StepValue.directSymbol]
 simp only [Nat.not_lt.mpr v,or_false]
 rw [weighted,net,mul_read,read_mul,Nat.mul_assoc (3*select m l),
   Rat.natCast_mul,Rat.natCast_mul 3,left_eq _ _ (by omega),normalized _ _ _ _ v d]
 rw [show (↑(3:Nat) : Rat)=3 from rfl]
 by_cases u : l < m
 · simp only [if_pos u,column]; ac_rfl
 · simp only [if_neg u,column]; ac_rfl
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
variable {m h l : Nat}
local instance dgsMulA : Std.Associative (α:=Rat) (· * ·):=⟨Rat.mul_assoc⟩
local instance dgsMulC : Std.Commutative (α:=Rat) (· * ·):=⟨Rat.mul_comm⟩
local instance dgsAddA : Std.Associative (α:=Rat) (· + ·):=⟨Rat.add_assoc⟩
local instance dgsAddC : Std.Commutative (α:=Rat) (· + ·):=⟨Rat.add_comm⟩
theorem missed_eq (g : Page) (i : Nat) (v : m ≤ 3) (d : h ≤ 3) :
  net (missed g i m h * multiplier i m h) =
   amount i m m h * ((h : Rat) * ((1 + StepValue.rebate m false) *
    StepValue.side (column g) i m m h)):=by
 rw [missed,net,mul_read,read_mul,Rat.natCast_mul,Rat.natCast_mul,bit_eq,far_eq,
  normalized _ _ _ _ v d,Nat.sub_self,Rat.pow_zero,Rat.mul_one,
  StepValue.side,if_pos ⟨rfl,v⟩,column]
 ac_rfl
theorem no_side (g : Page) (i m l h : Nat) (k : l < m) :
  tariff (column g) i m l h=amount i m l h * StepValue.primary (column g) m l h:=by
 rw [tariff,StepValue.side,if_neg (by omega),Rat.mul_zero,Rat.mul_zero,Rat.add_zero]
theorem side_diag (g : Page) (i m h : Nat) :
  tariff (column g) i m m h =
   amount i m m h * StepValue.primary (column g) m m h +
   amount i m m h * ((h : Rat) * ((1 + StepValue.rebate m false) *
    StepValue.side (column g) i m m h)):=by
 rw [tariff,Rat.mul_add]
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
end
section
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
local instance dgbMulA : Std.Associative (α:=Rat) (· * ·):=⟨Rat.mul_assoc⟩
local instance dgbMulC : Std.Commutative (α:=Rat) (· * ·):=⟨Rat.mul_comm⟩
local instance dgbAddA : Std.Associative (α:=Rat) (· + ·):=⟨Rat.add_assoc⟩
local instance dgbAddC : Std.Commutative (α:=Rat) (· + ·):=⟨Rat.add_comm⟩
def sumRat (f : Nat→ Rat) : Nat→ Rat
 | 0=>f 0
 | n+1=>sumRat f n + f (n+1)
theorem net_add (a b : Nat) : net (a+b)=net a + net b:=by
 rw [net,net,net,read_add,Rat.add_mul]
theorem net_sum (f : Nat→ Nat) (n a : Nat) :
  net (addThrough f n * a)=sumRat (fun j=>net (f j * a)) n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [addThrough,Nat.add_mul,net_add,ih,sumRat]
theorem net_congr (f g : Nat→ Rat) (n : Nat) (e : ∀ j,j ≤ n→ f j=g j) :
  sumRat f n=sumRat g n:=by
 induction n with
 | zero=>exact e 0 (by decide)
 | succ n ih=>rw [sumRat,sumRat,e _ (Nat.le_refl _),ih (fun j u=>e _ (by omega))]
theorem binom_rows (m : Nat) (u : m ≤ 3) (f g : Nat→ Rat) (v : Rat)
   (h : ∀ l,l < m→ f l=g l) (e : f m=g m + v) :
   binom m f 0=sumRat (fun l=>(select m l : Rat)*g l) m + v:=by
 have one : (↑(1:Nat) : Rat)=1:=rfl
 have two : (↑(2:Nat) : Rat)=1+1:=by decide +kernel
 have three : (↑(3:Nat) : Rat)=1+1+1:=by decide +kernel
 rcases (show m=0∨m=1∨m=2∨m=3 by omega) with rfl|rfl|rfl|rfl
 · change f 0=(↑(1:Nat) : Rat)*g 0 + _
   rw [one,Rat.one_mul,e]
 · change f 0 + f 1=(↑(1:Nat) : Rat)*g 0 + (↑(1:Nat) : Rat)*g 1 + _
   rw [one,Rat.one_mul,Rat.one_mul,h _ (by decide),e,Rat.add_assoc]
 · change _=(↑(1:Nat) : Rat)*g 0 + (↑(2:Nat) : Rat)*g 1 + (↑(1:Nat) : Rat)*g 2 + _
   simp only [binom,Nat.reduceAdd,h 0 (by decide),h 1 (by decide),e,one,two,
     Rat.add_mul,Rat.one_mul]
   ac_rfl
 · change _=(↑(1:Nat) : Rat)*g 0 + (↑(3:Nat) : Rat)*g 1 +
     (↑(3:Nat) : Rat)*g 2 + (↑(1:Nat) : Rat)*g 3 + _
   simp only [binom,Nat.reduceAdd,h 0 (by decide),h 1 (by decide),h 2 (by decide),
     e,one,three,Rat.add_mul,Rat.one_mul]
   ac_rfl
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
variable {m h : Nat}
theorem ordinary_eq (g : Page) (i m h : Nat) :
   ordinary g i m h=addThrough (piece g i m h) m:=by
 by_cases e : m=0
 · subst m
   rfl
 · rw [ordinary,if_neg e]
   congr
   funext j
   rw [piece,if_neg e]
theorem exact_cost (g : Page) (i : Nat) (u : m ≤ 3) (d : h ≤ 3) :
  UniformPower.series (column g) i m h=net (numerator g i m h):=by
 rw [UniformPower.series,numerator,Nat.mul_assoc]
 change _=net ((ordinary g i m h + missed g i m h) * multiplier i m h)
 rw [Nat.add_mul,net_add,ordinary_eq,net_sum,missed_eq g i u d]
 have b:=binom_rows m u (fun l=>tariff (column g) i m l h)
  (fun l=>amount i m l h * StepValue.primary (column g) m l h) _
  (fun l k=>no_side g i m l h k) (side_diag g i m h)
 rw [b]
 congr 1
 exact net_congr _ _ _ fun j _=>(piece_eq (l:=j) g i u d).symm
theorem exact_tail (c : Nat) : ForwardBound.late (read c)=net (c * (3*2^33)):=by
 rw [ForwardBound.late,net,mul_read,Rat.mul_assoc,Rat.mul_assoc]
 congr 1
 decide +kernel
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
end
section
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
theorem peel (f : Nat→ Nat) (r : Nat) :
  addThrough f (r+1)=f 0 + addThrough (fun j=>f (j+1)) r:=by
 induction r with
 | zero=>rfl
 | succ r ih=>rw [addThrough,ih,addThrough.eq_2 (fun j=>f (j+1)) r,Nat.add_assoc]
theorem cast_net (x k : Nat) : net (k*x)=k * net x:=by
 rw [net,net,read_mul,Rat.mul_assoc]
theorem net_cut (f : Nat→ Rat) (t : Rat) (v : ForwardBound.Coeff) (d r : Nat)
   (z : Row) (e : ∀ j,j < r→ f (d+j)=net (entry z (d+j)))
   (a : t=net (entry z (d+r))) :
   ForwardBound.cut f t v d r =
     net (addThrough (fun j=>v j * entry z (d+j)) r):=by
 induction r generalizing d v with
 | zero=>rw [ForwardBound.cut,a,addThrough,cast_net]
 | succ r ih =>
   have b : d+1+r=d+(r+1):=by omega
   rw [ForwardBound.cut,peel,net_add,cast_net,Nat.add_zero]
   have u:=e 0 (by omega)
   rw [Nat.add_zero] at u
   rw [u,ih (ForwardBound.shift v) (d+1) _ (by rwa [b])]
   · simp only [ForwardBound.shift,Nat.add_assoc,Nat.add_comm 1,Nat.add_zero]
   · intro j h
     rw [show d+1+j=d+(j+1) by omega]
     exact e (j+1) (by omega)
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
variable {m d : Nat}
theorem item (g : Page) (i : Nat) (u : m ≤ 3) {j : Nat} (e : j < 4) :
    UniformPower.series (column g) i m j=net (entry (amounts g i m) j):=by
  rw [exact_cost g i u (show j ≤ 3 by omega)]
  rcases (show j=0∨j=1∨j=2∨j=3 by omega) with rfl|rfl|rfl|rfl <;> rfl
theorem last_item (g : Page) (i m : Nat) :
  ForwardBound.late (read (bound g))=net (entry (amounts g i m) 4):=by
 rw [exact_tail]
 change _=net ((bound g * (3*2^33))*4^0)
 rw [Nat.pow_zero,Nat.mul_one]
theorem net_score (g : Page) (i n : Nat) (u : m ≤ 3) (v : d ≤ 4) :
  ForwardBound.short n (UniformPower.series (column g) i m) (read (bound g)) d *
   32^d=net (score n (amounts g i m) d):=by
 have a : d+(4-d)=4:=by omega
 rw [ForwardBound.short,net_cut _ _ _ _ _ (amounts g i m)
  (fun j h=>item g i u (by omega)) (by rw [a,last_item])]
 rw [score,Nat.mul_comm,cast_net,Rat.natCast_pow,Rat.mul_comm]
 rfl
theorem largest_ge (r : Row) (i n : Nat) (h : d ≤ 4) (e : i < 10→ d=0) :
   score n r d ≤ largest i n r:=by
 rw [largest]
 split
 next a=>rw [e a]; exact Nat.le_refl _
 next =>
   rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
     simp [maximum]
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
variable {G H : Column} {c z : Rat}
theorem more (b : ∀ s n,G s n ≤ H s n) (i m l h : Nat) :
   tariff G i m l h ≤ tariff H i m l h:=by
 apply Rat.mul_le_mul_of_nonneg_left _ (StepValue.amount_nn _ _ _ _)
 apply add_bound
 · rw [StepValue.primary,StepValue.primary]
   split
   · exact Rat.le_refl
   · exact b _ _
 · apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
   apply Rat.mul_le_mul_of_nonneg_left _ (Rat.add_nonneg rat_one (StepValue.rebate_nn _ _))
   rw [StepValue.side,StepValue.side]
   split
   · exact Rat.mul_le_mul_of_nonneg_left (b _ _) (Rat.pow_nonneg beta_nn)
   · exact Rat.le_refl
theorem transfer (b : ∀ s n,G s n ≤ H s n) {i m n : Nat}
    (h : ForwardBound.test i n (UniformPower.series H i m) c z) :
    ForwardBound.test i n (UniformPower.series G i m) c z:=by
  intro d v e
  apply Rat.le_trans _ (h d v e)
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.pow_nonneg (by decide))
  apply ForwardBound.cut_mono _ _ _ Rat.le_refl
  intro j _ _
  exact binom_mono _ _ _ _ fun l=>more b _ _ l j
theorem computed (g : Page) (i m q : Nat) (v : m ≤ 3) :
  ForwardBound.test i (q-m) (UniformPower.series (column g) i m)
   (read (bound g)) (read (value q i g m)):=by
 intro d a e
 rw [net_score g i _ v a,value,net]
 apply Rat.le_trans _ (rounded _ _ (by decide +kernel))
 exact Rat.mul_le_mul_of_nonneg_right (read_mono (largest_ge _ _ _ a e))
  (Rat.le_of_lt (unit_pos (by decide +kernel)))
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
end
section
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
theorem first_four (q i : Nat) (g : Page) (m : Nat) (u : m ≤ 3) :
  entry (previous q i g) m=value q i g m:=by
 rcases (show m=0∨m=1∨m=2∨m=3 by omega) with rfl|rfl|rfl|rfl <;> rfl
theorem rest (q i : Nat) (g : Page) (m : Nat) (u : 4 ≤ m) :
  48 * read (bound g) * 4^(m-4)=read (entry (previous q i g) m):=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le u
 rw [Nat.add_sub_cancel_left,Nat.add_comm 4,entry,decode,previous,read_mul]
 rfl
theorem daily (q : Nat) : ForwardBound.days q (table q):=by
 intro i hi w
 let g:=page i (ledger q (i+1)) w
 have h : ∀ s n,StepValue.after (table q) i w s n ≤ column g s n:=paid q i w
 have f (m : Nat) : table q i m w=read (entry (previous q i g) m):=by
   rw [table,cell,equation _ _ hi]
   rfl
 refine ⟨read (bound g),read_nn _,?_,?_,?_⟩
 · exact fun s a n=>Rat.le_trans (h s n) (enough g s a n)
 · intro m u
   rw [f,first_four _ _ _ _ u]
   exact transfer h (computed _ _ _ _ u)
 · intro m u
   rw [f,rest _ _ _ m u]
   exact Rat.le_refl
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.G2.ClipBridge.Pop.ForwardBound (select test)
open A156.G2.ClipBridge.Pop.RankCycle (yes no ending)
open A156.C4 (Owner)
theorem bound_mean :
  ∀ (g : Owner) (n q : Nat),n ≤ q→ q ≤ 64→
   localMean g n ≤ StepValue.initialCost (rep g) n (table q) :=
 fun g n q v u=>ForwardBound.result g n q _ v u (table_good q) (terminal_ge q) (daily q)
end
end A156.G2.ClipBridge.Pop.ScalarGrid
end
end
section
section
namespace A156.G2.ClipBridge.Pop.FirstCost
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.Sampling (Position)
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.ScalarGrid (Row read entry ledger table)
open A156.G2.ClipBridge.Pop.ForwardBound (select cut)
def bounded (l : List Nat):=l.all (fun k=>decide (k ≤ 2^64))=true
theorem contained (l : List Nat) (h : bounded l) (k : Nat) :
  l.getD k (2^64) ≤ 2^64:=by
 induction l generalizing k with
 | nil=>simp [List.getD]
 | cons x l ih =>
  simp only [bounded,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
  cases k with
  | zero=>exact h.1
  | succ k=>exact ih h.2 k
theorem limits (p : Position) (m : Nat) :
  bounded (Uptake.values (Uptake.divisor p) m):=by
 rcases Uptake.cases_d p with g|g|g <;> rw [g] <;>
  match m with
  | 0 | 1 | 2 | 3=>unfold bounded; decide +kernel
  | _+4=>exact (show bounded [] by rfl)
theorem one (p : Position) (m n : Nat) : Uptake.rate (Uptake.divisor p) m n ≤ 1:=by
 have h:=Rat.natCast_le_natCast.mpr (contained _ (limits p m) n)
 apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h
  (Rat.le_of_lt (unit_pos (Nat.two_pow_pos 64))))
 decide +kernel
end
end A156.G2.ClipBridge.Pop.FirstCost
end
section
namespace A156.G2.ClipBridge.Pop.FirstCost
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.Sampling (Position)
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.ScalarGrid (Row read entry ledger table)
open A156.G2.ClipBridge.Pop.ForwardBound (select cut)
def site (p : Position):=LeafPair.base p * 2
theorem site_nn (p : Position) : 0 ≤ site p :=
 Rat.mul_nonneg (Rat.le_of_lt (LeafPair.base_pos p)) (by decide)
theorem site_bound (p : Position) :
  (1+site p*4)^64 ≤ 2:=by
 have u : site p=unit (Uptake.divisor p) * 2:=rfl
 rw [u]
 rcases Uptake.cases_d p with e|e|e <;> rw [e] <;> decide +kernel
theorem folded (f : Nat→ Rat) (b : Prop) (v : ∀ j,f j ≤ 1) (m k : Nat) :
   TraceSum.fold b f m k ≤ 2^m:=by
 induction m generalizing k with
 | zero=>rw [TraceSum.fold,Rat.pow_zero]; exact v _
 | succ m ih =>
   rw [TraceSum.fold]
   split
   · apply Rat.le_trans (add_bound (ih _) (ih _))
     have e (x : Rat) : x+x ≤ x*2:=by
       rw [show (2:Rat)=1+1 by decide +kernel,Rat.mul_add,Rat.mul_one]
       exact Rat.le_refl
     rw [Rat.pow_succ]
     exact e _
   · exact Rat.le_trans (ih _) (UniformPower.inc_pow (by decide) (by omega))
theorem price (p : Position) (q m : Nat) :
  TraceSum.basePrice p q m ≤ site p ^ m:=by
 rw [TraceSum.basePrice,site,UniformPower.power_times]
 exact Rat.mul_le_mul_of_nonneg_left (folded _ _ (fun j=>one p j _) _ _)
  (Rat.pow_nonneg (Rat.le_of_lt (LeafPair.base_pos p)))
end
end A156.G2.ClipBridge.Pop.FirstCost
end
section
namespace A156.G2.ClipBridge.Pop.FirstCost
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.Sampling (Position)
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.ScalarGrid (Row read entry ledger table)
open A156.G2.ClipBridge.Pop.ForwardBound (select cut)
local instance fceMulA : Std.Associative (α:=Rat) (· * ·):=⟨Rat.mul_assoc⟩
local instance fceMulC : Std.Commutative (α:=Rat) (· * ·):=⟨Rat.mul_comm⟩
local instance fceAddA : Std.Associative (α:=Rat) (· + ·):=⟨Rat.add_assoc⟩
local instance fceAddC : Std.Commutative (α:=Rat) (· + ·):=⟨Rat.add_comm⟩
def item (p : Position) (n : Nat) (r : ScalarGrid.Row) (m : Nat) :=
 TraceSum.basePrice p n m * ScalarGrid.read (entry r m)
def afterFour (p : Position) (r : ScalarGrid.Row):=site p ^ 4 * ScalarGrid.read r.e
theorem from_four (p : Position) (n : Nat) (r : ScalarGrid.Row) (k : Nat) :
  item p n r (4+k) ≤ afterFour p r * (site p*4)^k:=by
 rw [item]
 apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (price p n _) (ScalarGrid.read_nn _))
 rw [Journal.power,Nat.add_comm 4,entry,ScalarGrid.decode,afterFour,
  UniformPower.power_times]
 apply StepValue.le_eq
 ac_rfl
theorem bounded_tail (p : Position) (n : Nat) (r : ScalarGrid.Row) (k : Nat) (u : k ≤ 64) :
  binom k (item p n r) 4 ≤ afterFour p r * 2:=by
 apply Rat.le_trans (UniformPower.plain_power _ _ _ _ _ (from_four p n r))
 apply Rat.mul_le_mul_of_nonneg_left _
  (Rat.mul_nonneg (Rat.pow_nonneg (site_nn p)) (ScalarGrid.read_nn _))
 apply Rat.le_trans _ (site_bound p)
 apply UniformPower.inc_pow _ u
 have a : (1:Rat)+0 ≤ 1+site p*4 :=
  Rat.add_le_add_left.mpr (Rat.mul_nonneg (site_nn p) (by decide))
 rwa [Rat.add_zero] at a
def total (p : Position) (n : Nat) (r : ScalarGrid.Row) :=
 ForwardBound.cut (item p n r) (afterFour p r*2) (ForwardBound.select n) 0 4
theorem short_start (p : Position) (n : Nat) (r : ScalarGrid.Row) (h : n ≤ 64) :
  binom n (item p n r) 0 ≤ total p n r :=
 ForwardBound.truncate n 0 4 (fun k u=>bounded_tail p n r k (Nat.le_trans u h))
end
end A156.G2.ClipBridge.Pop.FirstCost
end
section
namespace A156.G2.ClipBridge.Pop.FirstCost
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.Sampling (Position)
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.ScalarGrid (Row read entry ledger table)
open A156.G2.ClipBridge.Pop.ForwardBound (select cut)
theorem result :
  ∀ (g : Owner) (n q : Nat) (r : ScalarGrid.Row),n ≤ q→ q ≤ 64→
   ledger q 0 RankCycle.initial=r→ localMean g n ≤ total (rep g) n r :=
 fun g n q r h u k=>by
  subst r
  apply Rat.le_trans (ScalarGrid.bound_mean g n q h u)
  exact short_start _ _ _ (Nat.le_trans h u)
end
end A156.G2.ClipBridge.Pop.FirstCost
end
end
section
section
namespace A156.G2.ClipBridge.Pop.FirstCost
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.Sampling (Position)
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.ScalarGrid (Row read entry ledger table)
open A156.G2.ClipBridge.Pop.ForwardBound (select cut)
def evalFold (both : Bool) (f : Nat→ Rat) : Nat→ Nat→ Rat
 | 0,k=>f k
 | m+1,k=>if both then evalFold both f m (k+1) + evalFold both f m k
  else evalFold both f m (k+1)
theorem eval_eq (p : Prop) [Decidable p] (f : Nat→ Rat) (m k : Nat) :
  evalFold (decide p) f m k=TraceSum.fold p f m k:=by
 induction m generalizing k with
 | zero=>rfl
 | succ m ih =>
  rw [evalFold,TraceSum.fold]
  rw [ih,ih]
  by_cases e : p <;> simp [e]
def atStart (p : Position) (n : Nat) (r : ScalarGrid.Row) (m : Nat) :=
 LeafPair.base p ^ m *
  evalFold (decide (Uptake.divisor p=4096))
   (fun j=>Uptake.rate (Uptake.divisor p) j (n-m)) m 0 *
  ScalarGrid.read (entry r m)
def evalTotal (p : Position) (n : Nat) (r : ScalarGrid.Row) :=
 ForwardBound.cut (atStart p n r) (afterFour p r*2) (ForwardBound.select n) 0 4
theorem same (p : Position) (n : Nat) (r : ScalarGrid.Row) :
  evalTotal p n r=total p n r:=by
 have e : atStart p n r=item p n r:=by
  funext m
  rw [atStart,eval_eq]
  rfl
 rw [evalTotal,e,total]
end
end A156.G2.ClipBridge.Pop.FirstCost
end
section
namespace A156.G2.ClipBridge.Pop.FirstCost
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.Sampling (Position)
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.ScalarGrid (Row read entry ledger table)
open A156.G2.ClipBridge.Pop.ForwardBound (select cut)
def ok (g : Owner) (n : Nat) (r : ScalarGrid.Row) : Bool :=
 decide (evalTotal (rep g) n r * ((2^112 * 5^(n-29) : Nat) : Rat) ≤
  ((HighCurve.initial g * 7^(n-29) : Nat) : Rat))
def three (n : Nat) (r : ScalarGrid.Row) :=
 ok .u16 n r && ok .u32 n r && ok .u64 n r
def range (r : ScalarGrid.Row) (q : Nat) : Nat→ Bool
 | 0=>three q r
 | k+1=>range r q k && three (q-(k+1)) r
theorem one_case {n : Nat} {r : ScalarGrid.Row} (u : three n r=true) (g : Owner) :
    ok g n r=true:=by
  simp only [three,Bool.and_eq_true] at u
  cases g
  · exact u.1.1
  · exact u.1.2
  · exact u.2
theorem includes {r : ScalarGrid.Row} {n q k : Nat}
    (v : range r q k=true) (a : q-k ≤ n) (b : n ≤ q) : three n r=true:=by
  induction k with
  | zero =>
    have h : n=q:=by omega
    subst n
    exact v
  | succ k ih =>
    rw [range,Bool.and_eq_true] at v
    by_cases d : n=q-(k+1)
    · rw [d,v.2]
    · exact ih v.1 (by omega)
end
end A156.G2.ClipBridge.Pop.FirstCost
end
section
namespace A156.G2.ClipBridge.Pop.FirstCost
noncomputable section
open scoped Classical
open A156.Tail A156.Partition
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
open A156.G2.ClipBridge.Pop.Outcomes (Group Key)
open A156.G2.ClipBridge.Pop.ReserveSlots
open A156.G2.ClipBridge.Pop.FactorSteps (Grid binom aggregate)
open A156.G2.ClipBridge.Pop.RankCycle (Symbol Carry)
open A156.G2.ClipBridge.Pop.Timers (Clocks OptionAt)
open A156.G2.ClipBridge.Pop.StepValue (Column Table tariff amount good valid)
open A156.G2.ClipBridge.Pop.FactorSteps (add_bound binom_mono binom_nn)
open A156.Sampling (Position)
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.ScalarGrid (Row read entry ledger table)
open A156.G2.ClipBridge.Pop.ForwardBound (select cut)
def interval (a q : Nat) :=
 ∀ (g : Owner) (n : Nat),a ≤ n→ n ≤ q→ HighCurve.condition g n
theorem interval_of {q : Nat} {r : ScalarGrid.Row} (a : Nat) (u : q ≤ 64)
    (h : ledger q 0 RankCycle.initial=r) (e : range r q (q-a)=true) :
    interval a q:=by
  intro g n lo hi
  have k:=one_case (includes e (n:=n) (by omega) hi) g
  rw [ok,decide_eq_true_eq,same] at k
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (result g n q r hi u h)
    Rat.natCast_nonneg) k
theorem merge {a b d : Nat} (u : interval a b) (v : interval (b+1) d) :
    interval a d:=by
  intro g n e w
  by_cases h : n ≤ b
  · exact u g n e h
  · exact v g n (by omega) w
end
end A156.G2.ClipBridge.Pop.FirstCost
end
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at29_36 : ledger 29 36 RankCycle.initial =
    ⟨0x1c63865161f37ab5fbe1c3080ac4caaaaaaaaaaaaaaab,
     0x16d2251d59f5d86966849d13db310352e71c71c71c71c73,
     0x1beef3ca6516b940b6d12b7bac249afe3515555555555556,
     0x3ca67a4384a9c1814aed65ff8dca9c6a8e1c71c71c71c71d,
     0x136e94731fcf86d1200000000000000000000000000000000⟩ :=
 by decide +kernel
theorem at29_33 : ledger 29 33 RankCycle.initial =
    ⟨0x28389f9e51d9c10f1ed5efad886bcd53d9fd7cd69b9,
     0x278c067ab821244d63d458e5704e0fa2f1e7ab38b3ce1,
     0x3c9d95c87e1d30a830ef30cec2c1fb4ceb0e6707842a29,
     0xec94f9a13f0f2477bf49ef1c9ad6812adfda3c4a6314c0,
     0x3bbdd4ec434dfd9ff6fd75fdd50f289baadeeda04d3bce0⟩ :=
 chain (by decide) (by decide) at29_36 (by decide +kernel)
theorem at29_30 : ledger 29 30 RankCycle.initial =
    ⟨0x4bf21887cbef4b74a7989a51efd2b084d6fd9e93f,
     0x49feac8bc5843bbdff75eb1ad4a632ad3b5f82a7a59,
     0x7969c45e9b83a11439f22ac6a16c42db5808c679da80,
     0x205b0bcdf00ce8f42f81ecc56d180b0fab7b3a6316424,
     0x7c13a85c692c076e40044cf6025b7f60d7a2a002b0ca0⟩ :=
 chain (by decide) (by decide) at29_33 (by decide +kernel)
theorem at29_27 : ledger 29 27 RankCycle.initial =
    ⟨0x9d38617ba0f09b348e9ea9a6772ac54ea2b3497,
     0x8ee36889ddb7497c291204c8a186084e05ba6cf22,
     0xedefbd556a6321c5f381bc625692ce679b02c3dae9,
     0x40d366db7780bc9032abd33a32fa5a6f1914aa7ae41,
     0xf578db538f6f2cfb5e8ee14a0e9b504109d213049f0⟩ :=
 chain (by decide) (by decide) at29_30 (by decide +kernel)
theorem at29_24 : ledger 29 24 RankCycle.initial =
    ⟨0x13ca332de431c66ae06077d30c74b465aab2d7,
     0x11c5ed9f5513adef092711051612c850e629f96c,
     0x1d8e385e02f78993289886c48991cd189a9a58cab,
     0x83bcfd095912532c9846803cfdda80ba66b5e45e2,
     0x1efa4986fda73471a0d8792af98fdc1c9f073e7040⟩ :=
 chain (by decide) (by decide) at29_27 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at29_21 : ledger 29 21 RankCycle.initial =
    ⟨0x276bf99fb9e0d9e009f763551e033d1e8804,
     0x23600a97db420fc3c92f3745feb1581b59f05a,
     0x3ad042d7b58f0fa3c8cbd6a14dd0edbb70b88f5,
     0x106bdd507a8e9cd2440e0de40d26bf484bf08be4,
     0x3df4a31ee201a332e7b52229aa6fd686336f18d0⟩ :=
 chain (by decide) (by decide) at29_24 (by decide +kernel)
theorem at29_18 : ledger 29 18 RankCycle.initial =
    ⟨0x4e78089094454f2be16e9dc0fa0fea7176,
     0x4668661313db96564cbca4be1197fae4f528,
     0x750da6f75643c93cbbe5a60a3334756fb8c29,
     0x20b099799810a7728eeaa988e047f9f9f6b874,
     0x7b5ebf69346920a0a3a23ebb812d2c465f0dd0⟩ :=
 chain (by decide) (by decide) at29_21 (by decide +kernel)
theorem at29_15 : ledger 29 15 RankCycle.initial =
    ⟨0x9c2d92343d9075563e7407a4977755a6,
     0x8c21fdd9a5e0d6864926e34c4fcc4d0b6b,
     0xe8f83eeac4277c1b598de94a614c3f1dd8e,
     0x41103dc72a2ebc6b51f458e7b227901878c1,
     0xf58db02039ac1fbdb356eb03eb63302abc20⟩ :=
 chain (by decide) (by decide) at29_18 (by decide +kernel)
theorem at29_12 : ledger 29 12 RankCycle.initial =
    ⟨0x136d73e724b5ab4edf9c5f7eb20d24c,
     0x116e7e6c980013991c710e3a02774cb6f,
     0x1cfad99e6212314fdd587f365c4b5b5435,
     0x817ed75b1b3ddec932447a837ad6bb3c51,
     0x1e8b99535463b2420eb3083f8382cdd29a0⟩ :=
 chain (by decide) (by decide) at29_15 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at29_09 : ledger 29 9 RankCycle.initial =
    ⟨0x1785de38c9ca5a054f6798f2c52bf,
     0x27d9893ded4172fbb84d4a43948be65,
     0x3b7d4a1ee2b025b96154af3f59db6aa5,
     0x1065c36068d3c1a7edb108cbe58a60224,
     0x3d3e6bf4b6a9546e83355fc0cccd46860⟩ :=
 chain (by decide) (by decide) at29_12 (by decide +kernel)
theorem at29_06 : ledger 29 6 RankCycle.initial =
    ⟨0x2e3d5525fd961b44afcb2d57fa7,
     0x595c38e438bcd7c2e8d510ea2a868,
     0x81ad8c6c833e7acae7402bb1d60e1f,
     0x22b76590e4630e932e24c31106f6592,
     0x7fb64aeea4c11ffc623709ed5d64b20⟩ :=
 chain (by decide) (by decide) at29_09 (by decide +kernel)
theorem at29_03 : ledger 29 3 RankCycle.initial =
    ⟨0x3f2dc34cecfdd3cd06c6dd7d1,
     0xad6788a8b2bc0d4cee5b8a0bc30,
     0x11504d93ad30b58129e9914839372,
     0x4a6f225c54251e273074629c87643,
     0x114d036ea00c7e5f05fe77f9f05610⟩ :=
 chain (by decide) (by decide) at29_06 (by decide +kernel)
theorem at29_00 : ledger 29 0 RankCycle.initial =
    ⟨0x78d419c0f414c92f4152375,
     0x14ab8e17c446a2a26489949e70,
     0x22d44e7cef2e0808247df8cfb90,
     0x9a09f0d64ad1419ae8c3e51e51e,
     0x2408e386ec4ad8acb5ea138da190⟩ :=
 chain (by decide) (by decide) at29_03 (by decide +kernel)
theorem cost29 : FirstCost.interval 29 29 :=
 FirstCost.interval_of 29 (by decide) at29_00 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at30_36 : ledger 30 36 RankCycle.initial =
    ⟨0x1ca6cace4ab95ac480914dad483500000000000000001,
     0x172ae7908b5148a2a9a9a1a8a2e17e8873c71c71c71c71d,
     0x1bfc475d33e9af6eff4ddde5e384be783e038e38e38e38e4,
     0x3cc03b3b9503a5137de7eb4cb3536fe666dc000000000001,
     0x136e94731fcf86d1200000000000000000000000000000000⟩ :=
 by decide +kernel
theorem at30_33 : ledger 30 33 RankCycle.initial =
    ⟨0x29a36ae452ce8032b43d53781d851ead665fc538afe,
     0x28faaf776c837438057f124d25b639f60d6f2e1f341c4,
     0x3d7d9312fb12c451c289faab23b913afeeb9862228e620,
     0xeebd1f9eaddc68308ab9788df5e986d3c69f00ec826b5c,
     0x3c44d00b6cda743ecd3f56eeddf46e6925f582f22a826f0⟩ :=
 chain (by decide) (by decide) at30_36 (by decide +kernel)
theorem at30_30 : ledger 30 30 RankCycle.initial =
    ⟨0x5024ef6be06034bd2b8946366f27ab34208114713,
     0x4e1dab12d0787555b8d19a951ea6ed511adff23a2c1,
     0x7d14fd114cc754e0b9e07c8b20eea12f5c9ffd1f7091,
     0x2114dff13078b600050824eb65f0c124ca40099a58b46,
     0x7ef54680b5d836973298cf66d3602c8db0073660bf440⟩ :=
 chain (by decide) (by decide) at30_33 (by decide +kernel)
theorem at30_27 : ledger 30 27 RankCycle.initial =
    ⟨0xa8bfba37177c17fbfedc01c4e9bd54b197d7f1c,
     0x9986086dd1f3ca453db6de964388c6dde75ad79ba,
     0xf92c90b0c987116c8aa73333df66f6022739ba091d,
     0x434e780338501c02f36f8c566c0d802f74e48a2649e,
     0xff33e2179dce308ec12e52aacb20d3818fd1dc79160⟩ :=
 chain (by decide) (by decide) at30_30 (by decide +kernel)
theorem at30_24 : ledger 30 24 RankCycle.initial =
    ⟨0x1594055b2c41f30b151977111e4f54893f592b,
     0x136ef4874b8bb8bf87153bcd3618b8d867947ee8,
     0x1f7bf17b17f44c20545055a0d583290aff5b3281f,
     0x8b1294981c3898323a69dbe9ad63fdf0ded148b76,
     0x2084049d83e01a5772d250050b2548bd5184098200⟩ :=
 chain (by decide) (by decide) at30_27 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at30_21 : ledger 30 21 RankCycle.initial =
    ⟨0x2bbbf6cc8b370f160a8011afbf8c4a06af67,
     0x275ada5c066e9a67c3bbcd5d51e3fbb6e20340,
     0x3fbd609ee6e330e6de5f5ae10e4ba62cf0432b9,
     0x11a2344bc11734992cff1d68a96cd38e6527af84,
     0x4223ec8d611a3f2e9a25d3ec9ffc862238c9dda0⟩ :=
 chain (by decide) (by decide) at30_24 (by decide +kernel)
theorem at30_18 : ledger 30 18 RankCycle.initial =
    ⟨0x58918264298904b281f46df5f99a229578,
     0x4fb17e38dec0fbd1dc2f0cadf82ffe58b62f,
     0x8110a49abf9ef8159f6c907ec220dd6dde6a0,
     0x23b6642acbda4a623e131f017cdd6fa57c4c56,
     0x85fc1ac097ddf72f970f72e56dc329b153a8b0⟩ :=
 chain (by decide) (by decide) at30_21 (by decide +kernel)
theorem at30_15 : ledger 30 15 RankCycle.initial =
    ⟨0xb3591f38f722add93f8473dad89ba033,
     0xa16025965378d64c74ccec96fdef851ff7,
     0x1055902fd7ae41dc55f69b9f5a69404fb598,
     0x4850e805328350e2b74856796f4dedb138be,
     0x10f5174c3800f8e7c0b30b3b360d41be31210⟩ :=
 chain (by decide) (by decide) at30_18 (by decide +kernel)
theorem at30_12 : ledger 30 12 RankCycle.initial =
    ⟨0x16b2ba4600829c2daae8c2f42e634d3,
     0x146c6ee77930791c9babd0d641090fc5b,
     0x21136b50ae72460e23ebe2f8d40e5ebe72,
     0x926f7fa67519e030183bdc948a3bbc30ce,
     0x225671e57ec67b6324348a1c1ff10d86260⟩ :=
 chain (by decide) (by decide) at30_15 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at30_09 : ledger 30 9 RankCycle.initial =
    ⟨0x1d8ab2608d239530908769610f35f,
     0x2f9138e6140a5e59f45be6cdd1f5395,
     0x45227541b27da14fb3118f8ae670cc71,
     0x12e02fc0c966905706f2792b723d48549,
     0x4610068a9c8b200944ca992b83a5a3fc0⟩ :=
 chain (by decide) (by decide) at30_12 (by decide +kernel)
theorem at30_06 : ledger 30 6 RankCycle.initial =
    ⟨0x3bbfa64b5d1cfd78bef055eae59,
     0x6cdaf8427d184fe24b017b3d30cf7,
     0x99a3eaaccfc89b807944585bec6919,
     0x28ba2cf3e5c718e2efb687a60135fae,
     0x960e0d93c1ec903e485f52c2d6744d0⟩ :=
 chain (by decide) (by decide) at30_09 (by decide +kernel)
theorem at30_03 : ledger 30 3 RankCycle.initial =
    ⟨0x5343fab59f88a489d1fbd5454,
     0xd7355aefb138652c9947c1ef910,
     0x14e8440233adc631361783739ba58,
     0x5900ad1608452cf2aab1dc917b549,
     0x14b963669fb41ec501464a828f9080⟩ :=
 chain (by decide) (by decide) at30_06 (by decide +kernel)
theorem at30_00 : ledger 30 0 RankCycle.initial =
    ⟨0xa22695ce6b9065c0e84da09,
     0x1a1da77e0d3bb95a1806714965,
     0x2ad14227295945fbfb27ce72528,
     0xbb90b02fb471e0f06e28187b434,
     0x2b9c391d56b111bf1f8f63400d10⟩ :=
 chain (by decide) (by decide) at30_03 (by decide +kernel)
theorem cost30 : FirstCost.interval 30 30 :=
 FirstCost.interval_of 30 (by decide) at30_00 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at31_36 : ledger 31 36 RankCycle.initial =
    ⟨0x1cebb14910fc9c8054744023649540000000000000001,
     0x1783d934667132a77bfaa7c143a6a8af855555555555556,
     0x1c099f0bcf184ef41122075283eb46613d4e38e38e38e38f,
     0x3cda048d970db2e2ab87f2bf252d7abbf14e38e38e38e38f,
     0x136e94731fcf86d1200000000000000000000000000000000⟩ :=
 by decide +kernel
theorem at31_33 : ledger 31 33 RankCycle.initial =
    ⟨0x2b179455ec51f988da81d709e4cdbad3d7811e632e2,
     0x2a6fec8cd24a5ab49e6a4a7f5cd120058a23b54d1f26b,
     0x3e5f08f7750ef11616dbd363217fdb715fead5bcc95e6b,
     0xf0e81e725fdd0a117cc5e61c974fa18ef602ecccdc1ade,
     0x3ccc588238e850a2dd09b8d7695b009b4754fcb6cf86030⟩ :=
 chain (by decide) (by decide) at31_36 (by decide +kernel)
theorem at31_30 : ledger 31 30 RankCycle.initial =
    ⟨0x5482a56bd01996a1e2ba87c48a4558c4a31e99140,
     0x52620458f6db133af1ab18d67557f986bbd53b12db0,
     0x80d26eab8f65ed04a2e2267d69e2651a7d4c07a45fef,
     0x21d184e65582292d4844d901610e26d38695c31830a99,
     0x81e1b673f742309dea0675d571f2862a416176fd43a00⟩ :=
 chain (by decide) (by decide) at31_33 (by decide +kernel)
theorem at31_27 : ledger 31 27 RankCycle.initial =
    ⟨0xb4eb8cb48039167280fd4591048eeccbfe7bc73,
     0xa4ba921e7101db1493ba13464e16e1bfc841045f3,
     0x104cc3fcf5b4088b3867c7c5dbcd82469bc98858b2c,
     0x45db6b688cfeffef9345aff6bb5fbd42a3f0f08c0e7,
     0x10935c9c5d8bbaee33c52eeefb63a5800d0166368a30⟩ :=
 chain (by decide) (by decide) at31_30 (by decide +kernel)
theorem at31_24 : ledger 31 24 RankCycle.initial =
    ⟨0x177e323e5446af1e7a3f3b1a2fc2887c8bd11e,
     0x1536a20e2c7951d0a6d20ceb89ce7b2c9cc6044f,
     0x2182c83f24433dfe92ba771a3fafbe90225318c1b,
     0x92b9db8982b16d8ad0dcfce3bf77ec37a9aa61195,
     0x221cc1c95a8219833e3abe73c8e21f142924fbc500⟩ :=
 chain (by decide) (by decide) at31_27 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at31_21 : ledger 31 21 RankCycle.initial =
    ⟨0x306e55d155b2b17bf094bd5a7c44fe419f95,
     0x2bb23d96a7a70b91f47e48ccfc12c1167c8eff,
     0x4500682493606b3faa9f13256d8d8e5f1f7d875,
     0x12eb2caf14361ef23cafae53f03e534bbbf5be42,
     0x468d55814607f739ab9d5ffb596b6780a2d32670⟩ :=
 chain (by decide) (by decide) at31_24 (by decide +kernel)
theorem at31_18 : ledger 31 18 RankCycle.initial =
    ⟨0x63c20bf2e2bb78d751431aab8d06edbd93,
     0x59ffd32c7d8064c490d859a02a1078a37781,
     0x8e1be79c6e095c90980c86d8da2ee229406a1,
     0x26f809ea926ef56203ee4e7415e4d9867eca81,
     0x915b527e4e1339735bf58769d3f140ac52dee0⟩ :=
 chain (by decide) (by decide) at31_21 (by decide +kernel)
theorem at31_15 : ledger 31 15 RankCycle.initial =
    ⟨0xcd767a781e09aa4370d866cd4ea25699,
     0xb95cfd28b375c687dcb37b967ffac4639a,
     0x124af0464ba6bf11616cfbb676d47b1535c3,
     0x50426e560c4090861996892266c974c67d78,
     0x12b60a6824a14062ad08c8d092a0374730fd0⟩ :=
 chain (by decide) (by decide) at31_18 (by decide +kernel)
theorem at31_12 : ledger 31 12 RankCycle.initial =
    ⟨0x1a72b66cfd3acea4e3e49a98ec982ab,
     0x17dc5e190e8c51383f64da9306b9eac77,
     0x25ace8f1b0449f576fac210bd62201b600,
     0xa54cff0f6238d37acc26a9d2d63833013f,
     0x268974777bce1d9e1642af9a345186616f0⟩ :=
 chain (by decide) (by decide) at31_15 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at31_09 : ledger 31 9 RankCycle.initial =
    ⟨0x24ebea6fd7bd4469342c1e6dd197d,
     0x3899454d3cf9d787984fbd65c667d87,
     0x5028a1c265d4f13e795ff3d9f5c43bf8,
     0x15af0e2d7d85f7dfcab427e07e56c9eca,
     0x4ffea4343761f535edfd439ecfa2a5050⟩ :=
 chain (by decide) (by decide) at31_12 (by decide +kernel)
theorem at31_06 : ledger 31 6 RankCycle.initial =
    ⟨0x4cc69885038605423ac9765c2ef,
     0x8422b79622198843d2478e03e0785,
     0xb58d13b14a071b5ac8184d694e932d,
     0x2faa5a0788755973606f1b4e185d3b7,
     0xafdff75fefb32b4c7ec847dac3d41d0⟩ :=
 chain (by decide) (by decide) at31_09 (by decide +kernel)
theorem at31_03 : ledger 31 3 RankCycle.initial =
    ⟨0x6d18b58b9c20b842f28086946,
     0x10a1179b7de3656860ebe5599a3a,
     0x192c138c030445a8c7b1ca1be52b4,
     0x6a22c858fdaf4149c4db3e6b59dc2,
     0x18c18bbda849fa6a9a827f06b1c100⟩ :=
 chain (by decide) (by decide) at31_06 (by decide +kernel)
theorem at31_00 : ledger 31 0 RankCycle.initial =
    ⟨0xd845ce4a073565b4ef6f279,
     0x20dc3b00f95302516bc627645a,
     0x34777cc665b408477921683c4c1,
     0xe3b3ea48339f431a12222889ebb,
     0x34b8c8096a91cf00edd9474b7380⟩ :=
 chain (by decide) (by decide) at31_03 (by decide +kernel)
theorem cost31 : FirstCost.interval 31 31 :=
 FirstCost.interval_of 31 (by decide) at31_00 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at32_36 : ledger 32 36 RankCycle.initial =
    ⟨0x1d3239c5f0e577576a132d28289aaaaaaaaaaaaaaaaab,
     0x17dcfa2d08bd410739b2cce7eee27e73c7c71c71c71c71d,
     0x1c16fada77863cb4d72130d864f804b9c16aaaaaaaaaaaab,
     0x3cf3d63f5079659e2600e8e0fee6aec8448c71c71c71c71d,
     0x136e94731fcf86d1200000000000000000000000000000000⟩ :=
 by decide +kernel
theorem at32_33 : ledger 32 33 RankCycle.initial =
    ⟨0x2c954435a1fbd8c8c39e0d49f0fe3806a960bfe1a39,
     0x2bebc984d2ca9f84231cc83ee3d67021d39caf2fe2f1b,
     0x3f41f948a1b466a0c6d0c373168469b6f9e49813bd44fc,
     0xf315f936005ad4fa2ccd602cb8a79fe907f90a3d7b6943,
     0x3d546ed1d19cbf01e99f484394668dd7234516a763c47a0⟩ :=
 chain (by decide) (by decide) at32_36 (by decide +kernel)
theorem at32_30 : ledger 32 30 RankCycle.initial =
    ⟨0x590c85cdf3abe30c02bb7f62cfa75f36288142bd9,
     0x56cc89512a3f99af7fdd10e3df4e4c7be7117c58f1f,
     0x84a250dcaa75d0e724a0738fc4769d63eb5c66c285f6,
     0x229101f85b98a3097cf5df275fa93d5dc43b4a770d975,
     0x84d910f73545fc4579ef8c9b0686a12fdadc215445d50⟩ :=
 chain (by decide) (by decide) at32_33 (by decide +kernel)
theorem at32_27 : ledger 32 27 RankCycle.initial =
    ⟨0xc1c3129e1e3234a4f3aeb0af1a03385b390972c,
     0xb0863082fbbb31bb08319a4ed4b29b4f6d8e1d94e,
     0x110d1326109781abf6c3adef9ad1732c1e8b6f4bfd4,
     0x487a9bc5b014dee0bef5697702146c046efd53bddde,
     0x1137ffd94faa28923ee611dd403da0e7c8e5a0000c80⟩ :=
 chain (by decide) (by decide) at32_30 (by decide +kernel)
theorem at32_24 : ledger 32 24 RankCycle.initial =
    ⟨0x198a7ef7e5ee14bfcd91eb8f64485de5acafc0,
     0x171ea0797a9ccacaae685c44a2d850b2624bd369,
     0x23a3b09f5ebe6655cb69fefe1b3aa2b91a5693a8a,
     0x9ab5810ac773723aa98dc8fc3bfdea00e700aec53,
     0x23c4ee3191d9b30b4e5655f928b114d8b540cca040⟩ :=
 chain (by decide) (by decide) at32_27 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at32_21 : ledger 32 21 RankCycle.initial =
    ⟨0x358a338a798c07ccc87f91b8c432d624f6ed,
     0x306cea34c428e64b42620905b25cb00e750cc6,
     0x4a9dff13f13e6b3a19f193ecf12bb69dc25e96a,
     0x1447a97b75fb47cb7ca8a2d99e547e9d234c1803,
     0x4b33539b192a120079d000b07a8f53b884f0d2e0⟩ :=
 chain (by decide) (by decide) at32_24 (by decide +kernel)
theorem at32_18 : ledger 32 18 RankCycle.initial =
    ⟨0x7022d5b1b491a4fd8669894f43d38dad6d,
     0x656b228db94f6892bc84293992172b7fe70e,
     0x9c4231f17a027859d5d00d2416ac579537e62,
     0x2a795bab096193e7815107d25013355db3642b,
     0x9d87aae2f7a69db8eeb8edca0b061fba8d6f40⟩ :=
 chain (by decide) (by decide) at32_21 (by decide +kernel)
theorem at32_15 : ledger 32 15 RankCycle.initial =
    ⟨0xead789227d7436e5650a5918b08742a0,
     0xd465840c87f6952e22e982d32829ebc9db,
     0x1473d367ac422c9dcf4e795ee9be56947b4f,
     0x58f314fe78065a2651605ce0ce6609cb825f,
     0x149e735c065652c7b911b0e4a982914d4e950⟩ :=
 chain (by decide) (by decide) at32_18 (by decide +kernel)
theorem at32_12 : ledger 32 12 RankCycle.initial =
    ⟨0x1ebd0a9446f8d843aa4406a1de1bfb6,
     0x1bccf4b14ed8fc43cd172341691b26286,
     0x2ad507b4980141ed116b6537cc8ea11f9e,
     0xba47b4dde1eaa6e2a742a582ae87214210,
     0x2b2e38e67127c780704233ec0cb70af0b40⟩ :=
 chain (by decide) (by decide) at32_15 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at32_09 : ledger 32 9 RankCycle.initial =
    ⟨0x2deeed867e74718d2ecb946a251d6,
     0x4323e4fb0f106a3bd978cb2ed034fdf,
     0x5cbc228c4ac2c48ab54162533b3ab94b,
     0x18dc3b0d8c447bc09976adee46d163aef,
     0x5b29ace819e820fca41c4f796625d4d00⟩ :=
 chain (by decide) (by decide) at32_12 (by decide +kernel)
theorem at32_06 : ledger 32 6 RankCycle.initial =
    ⟨0x6222fc6f5bf794127246cb62f5d,
     0x9fdaa83f0211bab96a00f7187e6ef,
     0xd5fd24f660a8e103685868553cbf3d,
     0x37a8793e840649908eee6f1b44b42a7,
     0xcda6e87911bd09b704de4a7c4124720⟩ :=
 chain (by decide) (by decide) at32_09 (by decide +kernel)
theorem at32_03 : ledger 32 3 RankCycle.initial =
    ⟨0x8e257596bdda15d0346d8135e,
     0x147bec418f2a61271f8f45b0fbbc,
     0x1e3892ea242082ef7f82c6938ae40,
     0x7e3d36e0041f4ad642bde203736be,
     0x1d7e5116c63a7900ccb044845bb930⟩ :=
 chain (by decide) (by decide) at32_06 (by decide +kernel)
theorem at32_00 : ledger 32 0 RankCycle.initial =
    ⟨0x11ed5cdd3ecb2d5895c58054,
     0x292f0a1649860ec983a58c1be1,
     0x40171904fde5092d7376109fb8b,
     0x113a1b376aa2562ad9475892f045,
     0x3feb48c8c932b44b131876500c00⟩ :=
 chain (by decide) (by decide) at32_03 (by decide +kernel)
theorem cost32 : FirstCost.interval 32 32 :=
 FirstCost.interval_of 32 (by decide) at32_00 (by decide +kernel)
theorem band32 : FirstCost.interval 29 32 :=
 FirstCost.merge (FirstCost.merge (FirstCost.merge (cost29) cost30) cost31) cost32
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at33_36 : ledger 33 36 RankCycle.initial =
    ⟨0x1ddf14e3a32d7185975777abbc0370000000000000001,
     0x18364a9f8caa9dccc753b0c5f517c001f1c71c71c71c71d,
     0x1c245acd8c8f9d43facaf54c3a28a95b806e38e38e38e38f,
     0x3d0db056ab9bfd1e79f654d98938a26a63c0000000000001,
     0x136e94731fcf86d1200000000000000000000000000000000⟩ :=
 by decide +kernel
theorem at33_33 : ledger 33 33 RankCycle.initial =
    ⟨0x2e1da19483b3e855dd2f78beb582556573a88715571,
     0x2d7197b355e49e5c69a438cb0ba30d0f4377916703fa2,
     0x4027325d45e8cd3f9a517640dd79b2179238d17264a232,
     0xf547f105923a0b3bc1b0acb5c3f1a012f2b988ec3be4a2,
     0x3ddd6d3d327107635606a3fe360e2c1a25641f7afb1ed10⟩ :=
 chain (by decide) (by decide) at33_36 (by decide +kernel)
theorem at33_30 : ledger 33 30 RankCycle.initial =
    ⟨0x5dc84c67b09775734f1837aa95c1f8098d746df9f,
     0x5b628591892c17b69bb5db5a61b62999233e2cb9210,
     0x8889a98c488ea02978e973e5457165f427831db08482,
     0x23542df6a0dc1c1573157f7f52f7ee6771e5e4ff64a20,
     0x87df062ed1dbde394c3063317402e9f75aef121c2b700⟩ :=
 chain (by decide) (by decide) at33_33 (by decide +kernel)
theorem at33_27 : ledger 33 27 RankCycle.initial =
    ⟨0xcf56ac57afbaad24ee1c650efe453f13b5e8fae,
     0xbcf6afd04549140f55bf6c90fd14b43cc7152eeca,
     0x11d493e405a3f537dcc96bcae06037aee426f5cd083,
     0x4b2f1a338fbf9bedd5408fcaeeadf4b07fd3205c270,
     0x11e1ec515ccda2ef2edf359219226d79ca96688dfdd0⟩ :=
 chain (by decide) (by decide) at33_30 (by decide +kernel)
theorem at33_24 : ledger 33 24 RankCycle.initial =
    ⟨0x1bc55255f7bc831ecd14870dc75768f503fc44,
     0x1929c08b402bb02960fc0a133ccc75c569b2526a,
     0x25e139effeeaccd4b64faacf4992d5b2595cceee8,
     0xa30ed79a9e9cbe5a67e2059293d48691eb2908579,
     0x25b503c1166a0c4b81630053a38863ce4d4da28b80⟩ :=
 chain (by decide) (by decide) at33_27 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at33_21 : ledger 33 21 RankCycle.initial =
    ⟨0x3b1e9d070e7f61d12ca0d0c996b4c3324116,
     0x3594972caa517ed1898604dc123a569d19119f,
     0x509e8c05d01f75b11af66c52d6c7616e16159ba,
     0x15b99c1d87b7cb0b28e29cc3ab47a498c1b30b2d,
     0x50385104b81d30a229a4e3d585252e150619b4f0⟩ :=
 chain (by decide) (by decide) at33_24 (by decide +kernel)
theorem at33_18 : ledger 33 18 RankCycle.initial =
    ⟨0x7ddcd8b0e9a20a0181d4d207a9e8e7f1c0,
     0x72127d7bea53ab65ddb4dd2bf441d6c821f0,
     0xab9f5703f0d2199df3169bda7b22127e6bd51,
     0x2e4086888b0e4e9482b730e6cd85971aa41856,
     0xaac2c69137ebd2aef976df2b8f8ea7c0dc8d50⟩ :=
 chain (by decide) (by decide) at33_21 (by decide +kernel)
theorem at33_15 : ledger 33 15 RankCycle.initial =
    ⟨0x10bf365fdd98fdd95b957f9c3e708a8b3,
     0xf2d9c59f39a72d7c3a844a85e2e959deb5,
     0x16d5cf662aefd5a4ed149df362fb8f2b4a9c,
     0x6276d050163522eb2d35e4a7815478594228,
     0x16b8638254931ab0f13475fd7de2a691815a0⟩ :=
 chain (by decide) (by decide) at33_18 (by decide +kernel)
theorem at33_12 : ledger 33 12 RankCycle.initial =
    ⟨0x23a70e2cdfa4c40b7934b1baf455f39,
     0x2050170b461ec8e9d36ff9f5d8ba7bdaa,
     0x309d1abf450bd84009b331c5fc2db62586,
     0xd19e59be8e45bd399acc06fd110843e522,
     0x305e6ef551b30058453216f0c82e726e1a0⟩ :=
 chain (by decide) (by decide) at33_15 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at33_09 : ledger 33 9 RankCycle.initial =
    ⟨0x38ea0ad7666950538901b23128b77,
     0x4f6de0f01911122ca287f7b4fea261d,
     0x6b13754689ce6fe6311c812da463ce44,
     0x1c7400038778f33450cedaaf6dc017b26,
     0x684bfa829217c6c44971c0a722efe6110⟩ :=
 chain (by decide) (by decide) at33_12 (by decide +kernel)
theorem at33_06 : ledger 33 6 RankCycle.initial =
    ⟨0x7cd78ccd8ca240d5eeeeceef017,
     0xc0cd7857d6f5f783c2676283c8838,
     0xfba86914630037e5b0ddd1aba85f38,
     0x40dcb17696e9e7981c1a810d87265d1,
     0xeff9085fcbbaabda89835b2d2d41f10⟩ :=
 chain (by decide) (by decide) at33_09 (by decide +kernel)
theorem at33_03 : ledger 33 3 RankCycle.initial =
    ⟨0xb844b4d761322a503f15f7e6e,
     0x19263831186b290b53890609562b,
     0x2430cd713c21027125cdb731e161e,
     0x95ce3fde9f16499983d41161b64a3,
     0x230de18c07e575ab153e7096aabfd0⟩ :=
 chain (by decide) (by decide) at33_06 (by decide +kernel)
theorem at33_00 : ledger 33 0 RankCycle.initial =
    ⟨0x17a63ebd2a2e9b83a9d2f705,
     0x336e8031168b0693606108aee9,
     0x4e11df7f03a7a4178b0264055c7,
     0x14cca1c2594ea3e9ad8bfc96625c,
     0x4d4a25263186b5261b3c95967050⟩ :=
 chain (by decide) (by decide) at33_03 (by decide +kernel)
theorem cost33 : FirstCost.interval 33 33 :=
 FirstCost.interval_of 33 (by decide) at33_00 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at35_36 : ledger 35 36 RankCycle.initial =
    ⟨0x1fda695f3396e17061391b42cfa41aaaaaaaaaaaaaaab,
     0x18e97a8b997a3e1ba5cb7b5a032df3c31c71c71c71c71c8,
     0x1c3f273312851ff806af2cee5fb0e6c29000000000000001,
     0x3d417dcea7ca5da9f063fffc6fbdd0ca371c71c71c71c71d,
     0x136e94731fcf86d1200000000000000000000000000000000⟩ :=
 by decide +kernel
theorem at35_33 : ledger 35 33 RankCycle.initial =
    ⟨0x314da59cf26725962d47c6a6a86c523b78822604f4b,
     0x309693546377debc4da4b57f1541c5c65b4d627efd0b1,
     0x41f761143e97c6a3caec6ba239f81cd80fdb7b9a85a19e,
     0xf9b67bbd5cf098817316b6fb6e705173ed118a4cd5542e,
     0x3ef1a31e7bbec15e29dae4b370858eabd54eb53f3e1af00⟩ :=
 chain (by decide) (by decide) at35_36 (by decide +kernel)
theorem at35_30 : ledger 35 30 RankCycle.initial =
    ⟨0x67d54771249f9f3d3a0b04bdb484d40f361f98393,
     0x650e98ee5d3cfe9741bb1317c3e00e89f849c7cda34,
     0x9098fa1c6bfebbff0776dba6a75576069cd0cfc79f02,
     0x24e48e7fba6bd5dd759a8814c5d8b110dc97a98c60643,
     0x8e1219587e4b7026793fef218cccb52748c9cb919a200⟩ :=
 chain (by decide) (by decide) at35_33 (by decide +kernel)
theorem at35_27 : ledger 35 27 RankCycle.initial =
    ⟨0xecc78eac3ca4fe305ae33f74114630fdbab54cc,
     0xd7d4da0a9c23572a943a70fa4c033eb3617a621ec,
     0x1378e3dea8d2fe3e8acb05aca3a0b083c7ec09be010,
     0x50d5f46a82dd33515e70660009cd8ca9e8173308f64,
     0x134519e8fe0bce3756bf5b04d5d48fba630a408f8160⟩ :=
 chain (by decide) (by decide) at35_30 (by decide +kernel)
theorem at35_24 : ledger 35 24 RankCycle.initial =
    ⟨0x20bbedb89bb90e19f2b359f2657643cceac088,
     0x1db00298ee134f8f6796d9dfc9bd212acbefe7af,
     0x2ab4a0dfa8caae1a04c163f34f77f7d6842a80520,
     0xb4de86b037d34a451757cbeb99de6c1330058c0d1,
     0x29eddde9e91de05c649858fab35e13f58137a57480⟩ :=
 chain (by decide) (by decide) at35_27 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at35_21 : ledger 35 21 RankCycle.initial =
    ⟨0x47f64b6615b8db1f3cf7b515a7a1da69daa9,
     0x414799840fe186ec3dd8c82c2b17415c9af9aa,
     0x5dd9f7d09ba3834455062115c59201bf38996b4,
     0x18e0adfb63e9f48fa08f2898d8439123ac3842ad,
     0x5c19f855899e2213b3d12b4c56f66777c07df7d0⟩ :=
 chain (by decide) (by decide) at35_24 (by decide +kernel)
theorem at35_18 : ledger 35 18 RankCycle.initial =
    ⟨0x9e33cab85f017b68f5bbe554b8eee15478,
     0x8f83dfa45d31341b4c6b1643e190d24ea95f,
     0xce4e843cb7f6319ba89aa73b9fabd0738f23d,
     0x36b051c3c68a8fef2052854a0d1dee53bf1085,
     0xca71979a2d0fad82a1919979ed5d2128f927b0⟩ :=
 chain (by decide) (by decide) at35_21 (by decide +kernel)
theorem at35_15 : ledger 35 15 RankCycle.initial =
    ⟨0x15bc952ba39f669c227f56f346e6f2a51,
     0x13b7fff8ce5ad29787961f9edfc61d91f78,
     0x1c5873fde5b40e0b6d16d36ab16497d8bd15,
     0x7838a877cde0a64a0ed212fb72c4870be209,
     0x1bd077ebbbeec7bdb96d05af4d85732a17b60⟩ :=
 chain (by decide) (by decide) at35_18 (by decide +kernel)
theorem at35_12 : ledger 35 12 RankCycle.initial =
    ⟨0x2fc8e7bc626793df57a97d8be28ca40,
     0x2b5948fd915e72175e7ddc2b178d15202,
     0x3e5026a6aede57d6972e179826b8b878bd,
     0x108491bfce4184d05915085566c80db736f,
     0x3d25279fe7062c4a6f26621d9fa3b5ddb60⟩ :=
 chain (by decide) (by decide) at35_15 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at35_09 : ledger 35 9 RankCycle.initial =
    ⟨0x565b32e72c090e24bc95b8e6bb153,
     0x6e4cbf34d7781bef7604d46b9c7bdec,
     0x8df07ebe52c49ecb7db2292d8d899dc7,
     0x25152e54901ee7d4c7df6381094115058,
     0x883b4a7ee2134ca627949174ed2aef270⟩ :=
 chain (by decide) (by decide) at35_12 (by decide +kernel)
theorem at35_06 : ledger 35 6 RankCycle.initial =
    ⟨0xc74d987739d48f38477281096d6,
     0x1160861a2c173a22e0f179710a1d1b,
     0x159c6cb72bce1f5ea8169951934269e,
     0x5791cad40ea2cec4856e35ec7f7d567,
     0x144c40e9f2655b051053db2d47b997c0⟩ :=
 chain (by decide) (by decide) at35_09 (by decide +kernel)
theorem at35_03 : ledger 35 3 RankCycle.initial =
    ⟨0x13138809f46ef427d5fc6b4e7e,
     0x258cd367b3112e7b7124674e4c1d,
     0x33848b465dfcd2a823547885b7037,
     0xd190e8052fe2dcad4202af6b675d3,
     0x312d2be039ce8bb3935b93ca453fa0⟩ :=
 chain (by decide) (by decide) at35_06 (by decide +kernel)
theorem at35_00 : ledger 35 0 RankCycle.initial =
    ⟨0x2888cb9c990ab76233cc4e35,
     0x4f644c4fcba25fdfe203e9899a,
     0x72e6c02aa21df7cb19cde94b22c,
     0x1e17c8acfa1c1a0b68de5fca906a,
     0x70232b4cacacfcba7229b6776620⟩ :=
 chain (by decide) (by decide) at35_03 (by decide +kernel)
theorem cost35 : FirstCost.interval 34 35 :=
 FirstCost.interval_of 34 (by decide) at35_00 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at37_36 : ledger 37 36 RankCycle.initial =
    ⟨0x21fa1b98cb0d83efd4b7a9d6d2a9ea000000000000001,
     0x19a089aae14677b139e64ab19ceb57a2800000000000001,
     0x1c5a1d5d6bdcbb7aaaf3b48142b85ee8ede38e38e38e38e4,
     0x3d7579a592ff39c4d8bef4a09e54b05ed38e38e38e38e38f,
     0x136e94731fcf86d1200000000000000000000000000000000⟩ :=
 by decide +kernel
theorem at37_33 : ledger 37 33 RankCycle.initial =
    ⟨0x34aaae9c365593f3bc5ebcb78b52f450b1fc5e1f082,
     0x33dc0f269397d27fb06c20934b539bf1fa035a44fe388,
     0x43d19dabf44b130a8d6b4ddfa44d3596b6cd78a50dbd87,
     0xfe3921cc7900d674feec5e1cc6b9f465cf1949d3367ff3,
     0x400a972eea06228daea6499aa94999d74ce7dead88a31f0⟩ :=
 chain (by decide) (by decide) at37_36 (by decide +kernel)
theorem at37_30 : ledger 37 30 RankCycle.initial =
    ⟨0x72b333ffa9483b4d6f65514edcdee43cc729b964b,
     0x6f6b5e285cf26a431ed44f0f5b8882ccb950b5f7bd4,
     0x990165e4559a66af93a8496fae1dd5a86f27e3644058,
     0x26834d8e2ccc1e2119b1d6bf71620251bd956136624ae,
     0x947cc2d70577e4d89d72e92ac3187258a4d9595391470⟩ :=
 chain (by decide) (by decide) at37_33 (by decide +kernel)
theorem at37_27 : ledger 37 27 RankCycle.initial =
    ⟨0x10d7fd4ac97f5e3e878b92e3e0d3a19952d5f057,
     0xf585e2931fc80640cb23f32f6da56f854c8976c00,
     0x153ae394bcbfcf24bd310aa241409aa8337e3b9820a,
     0x56d61374b1e2f5f65d74056aa3b24fd6b8369847f41,
     0x14bd88aa85f047d9036422c57d22a710da536f4bd270⟩ :=
 chain (by decide) (by decide) at37_30 (by decide +kernel)
theorem at37_24 : ledger 37 24 RankCycle.initial =
    ⟨0x266b0cce8b823236cc49b5843e97389ec0ac24,
     0x22d97ba6e7c920fc81b5d79805e43c481e342523,
     0x3005d68dc7b6aff0c06b5eaad4963003f60d7d928,
     0xc841de3d0a582ec760375ca188d49e059420520a8,
     0x2e874c1066ceefbfbf913918591969dfee38d500e0⟩ :=
 chain (by decide) (by decide) at37_27 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at37_21 : ledger 37 21 RankCycle.initial =
    ⟨0x57220f37b37e9f4714a7319a7530e237169c,
     0x4f0f423c4a320bfc11c8a3af7dba4e1803bde9,
     0x6cdf9c74a486af685d1c052197af483d7f6dc6b,
     0x1c68c43b1cf1a82f5eab5406bdfddfe4d0f87ebd,
     0x696db461dc0bd6ff04e9ff7429ea7dfbe2005910⟩ :=
 chain (by decide) (by decide) at37_24 (by decide +kernel)
theorem at37_18 : ledger 37 18 RankCycle.initial =
    ⟨0xc59e54604708a7780ddc6d3f3b6b2af1fa,
     0xb350275bf16efc6a62b3e27c63631b35a24e,
     0xf6e706cd51a4894d257e135e87090a12da052,
     0x406d0dfa6e4218547be13772cc578e717e4180,
     0xef1173e01291c325f9a255fb4e9e3590a388c0⟩ :=
 chain (by decide) (by decide) at37_21 (by decide +kernel)
theorem at37_15 : ledger 37 15 RankCycle.initial =
    ⟨0x1c030744b53a900886b1e031dc1891563,
     0x196ad0474ee5f9bdc0b8e11c1781d4ddcb4,
     0x22ff357cf21118acefd944b984fb39f5a393,
     0x921bb2a72e516be157241ffda90a79d5924a,
     0x21e2c66402cb74516fac6897e64f34a4853b0⟩ :=
 chain (by decide) (by decide) at37_18 (by decide +kernel)
theorem at37_12 : ledger 37 12 RankCycle.initial =
    ⟨0x3f8770382fc52388d9c64a11aee77f5,
     0x39a50f44e313662788fa67c0c5451cb11,
     0x4f5ecf4d676f4924a98676768de5efb94b,
     0x14b5c144990b0f2ef0b69bfb2eb59428894,
     0x4cd9a7a742eebd47c4f100b5387e8a935e0⟩ :=
 chain (by decide) (by decide) at37_15 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end

