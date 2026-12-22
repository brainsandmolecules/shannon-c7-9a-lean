module

public import C9a.PrivDAGSepDefs

@[expose] public section

namespace C9aShannon.PrivDAGSep3
open C9aShannon.PrivDAGSep

theorem priv_sep_2_a : pFastCheckSepSlice 2001 2269 = true := by decide +kernel
theorem priv_sep_2_b : pFastCheckSepSlice 2269 2537 = true := by decide +kernel

end C9aShannon.PrivDAGSep3
