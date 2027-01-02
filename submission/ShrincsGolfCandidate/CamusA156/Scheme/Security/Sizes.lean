-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolf.Statements
set_option autoImplicit false
namespace A156.Yukon
open ShrincsGolf
abbrev exactSizes : Sizes:=⟨2738⟩
structure Implementation where
 layout : Layout
 image : Program→ Riscv.Image
def submitted (i : Implementation) : Submission:=⟨exactSizes,i.layout,i.image⟩
end A156.Yukon
