/-!
# RHO-B1 · Base-`2^320` limb decoder (`9L5` butterfly, `K = 2300`)

Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

def BASE320 : Nat := 2 ^ 320

def pk320 : List Nat → Nat
  | [] => 0
  | w :: ws => w + BASE320 * pk320 ws

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
