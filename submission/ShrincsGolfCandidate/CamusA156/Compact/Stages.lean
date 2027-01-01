-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Depot

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Depot
variable {im : Image} {b : Nat} {s : MachineState}

def rootArgs := [.ADDI .x3 .x0 0] ++ load .x4 work ++ load .x17 0xfd5a60 ++ load .x18 0xfe57e0 ++
    [.ADDI .x19 .x0 0]
def rootCode := rootArgs ++ Root.pairs
def topCode := Trees.code 0xf01158 0xf00198 origin 411
def litCode := Copy.code 0xf01bb8 0xfe57e0 167
def restCode := Trees.code 0xf012f8 0xf00198 0xfe5d18 2234
def expand := topCode ++ (rootCode ++ (litCode ++ restCode))

theorem roots (loc : Located im b rootCode) (h : Stock s) :
    ∃ u, Goes im b (b+58) s u (8+1559*8112) ∧ Fixed s u ∧ Wrote s u 0xfd5a60 (Root.pages 0 8112) := by
  unfold rootCode at loc
  let t := run s rootArgs
  have g : Goes im b (b+8) s t 8 := straight (front loc) rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have keep : Fixed s t := by
    refine ⟨rfl,?_⟩
    intro x hx
    cases x <;> first | contradiction | rfl
  have a : Root.At t work 0xfd5a60 8112 0 :=
    ⟨⟨by decide,by decide,h.split.1.copy rfl⟩,by decide,by decide,by decide,rfl,
      const_eq (x:=work) (by decide +kernel),const_eq (x:=0xfd5a60) (by decide +kernel),
      const_eq (x:=0xfe57e0) (by decide +kernel),rfl⟩
  obtain ⟨u,g',k',wrt⟩ := Root.fill (after loc) a (by decide)
  exact ⟨_,g.trans g',keep.trans k',wrt.left rfl⟩

theorem fit_of {p q n : Nat} (e : p%8=0 ∧ q%8=0 ∧ p+8*n≤2^24 ∧ q+8*n≤2^24 ∧
    (p+8*n ≤ q ∨ q+8*n ≤ p)) : Copy.Fit p q n :=
  ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2⟩

def charge := (10+62*411)+(8+1559*8112)+(6+5*167)+(10+62*2234)

theorem expansion (loc : Located im b expand) (h : Stock s) :
    ∃ u, Goes im b (b+189) s u charge ∧ Fixed s u ∧ Wrote s u origin full := by
  unfold expand topCode litCode restCode at loc
  obtain ⟨t1,g1,k1,w1⟩ := Trees.sound (front loc) (by decide +kernel) Trees.len1 (by decide) h.top
  rw [Trees.equal1] at w1
  have h1 := h.preserve w1 le_rfl
  have l1 := after loc
  obtain ⟨t2,g2,k2,w2⟩ := roots (front l1) h1
  have h2 := h1.preserve w2 (by decide)
  have l2 := after l1
  obtain ⟨t3,g3,k3,w3⟩ := Copy.sound (front l2) (by decide +kernel)
    (fit_of (by decide)) (by decide) lit_len h2.split.2.2.2.2
  have h3 := h2.preserve w3 (by decide)
  obtain ⟨t4,g4,k4,w4⟩ := Trees.sound (after l2) (by decide +kernel) Trees.len2 (by decide) h3.rest
  rw [Trees.equal2] at w4
  have right := w3.thenAt (q:=0xfe5d18) (by rw [lit_len]) w4
  have middle := w2.thenAt (q:=0xfe57e0) (by rw [Root.pages_len]) right
  have all := w1.thenAt (q:=0xfd5a60) (by rw [top_len];rfl) middle
  exact ⟨_,((g1.trans g2).trans g3).trans g4,((k1.trans k2).trans k3).trans k4,all⟩

end Depot
end A156.Compact
