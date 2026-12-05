import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JCertD0
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JCertD1
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JCertD2
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JCertD3
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JCertD4

/-!
# RHO-B1 · Kernel-checked `J` certificate (`9L5`, all 230 tuples `(m, v1, v2, d)`)
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

def jNum (m v1 v2 : Nat) (d : Fin 5) : Int :=
  match d.val with
  | 0 => jNumD0 m v1 v2
  | 1 => jNumD1 m v1 v2
  | 2 => jNumD2 m v1 v2
  | 3 => jNumD3 m v1 v2
  | _ => jNumD4 m v1 v2

theorem jNum_eq_ieJSum {m v1 v2 : Nat} {d : Fin 5}
    (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2) (hv : v1 + v2 ≤ 4) (hvm : v1 + v2 ≤ m) (hm10 : m ≤ 10) :
    jNum m v1 v2 d = ieJSum m v1 v2 d := by
  fin_cases d
  · exact jNumD0_eq hv1 hv2 hv hvm hm10
  · exact jNumD1_eq hv1 hv2 hv hvm hm10
  · exact jNumD2_eq hv1 hv2 hv hvm hm10
  · exact jNumD3_eq hv1 hv2 hv hvm hm10
  · exact jNumD4_eq hv1 hv2 hv hvm hm10

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
