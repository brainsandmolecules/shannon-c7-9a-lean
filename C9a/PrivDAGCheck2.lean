module

public import C9a.PrivDAGSepDefs

@[expose] public section

namespace C9aShannon.PrivDAGSep2
open C9aShannon.PrivDAGSep

theorem priv_sep_1_a : pFastCheckSepSlice 1344 1672 = true := by decide +kernel
theorem priv_sep_1_b : pFastCheckSepSlice 1672 2001 = true := by decide +kernel

end C9aShannon.PrivDAGSep2
