module

public import C9a.PrivDAGSepDefs

@[expose] public section

namespace C9aShannon.PrivDAGSep1
open C9aShannon.PrivDAGSep

theorem priv_sep_0_a : pFastCheckSepSlice 0 672 = true := by decide +kernel
theorem priv_sep_0_b : pFastCheckSepSlice 672 1344 = true := by decide +kernel

end C9aShannon.PrivDAGSep1
