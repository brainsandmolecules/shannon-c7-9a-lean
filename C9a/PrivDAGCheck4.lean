module

public import C9a.PrivDAGSepDefs

@[expose] public section

namespace C9aShannon.PrivDAGSep4
open C9aShannon.PrivDAGSep

theorem priv_sep_3_a : pFastCheckSepSlice 2537 2922 = true := by decide +kernel
theorem priv_sep_3_b : pFastCheckSepSlice 2922 3308 = true := by decide +kernel

end C9aShannon.PrivDAGSep4
