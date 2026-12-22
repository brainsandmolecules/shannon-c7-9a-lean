module

public import C9a.AggKernelCommon

@[expose] public section

namespace C9aShannon.AggKernel

open C9aShannon

private theorem shapeTablesData_eq_2_0 :
    (List.range 24).all (fun i => let s := i + 192; computeShapeTableB s == getShapeTableFast s) = true := by
  decide +kernel

private theorem shapeTablesData_eq_2_1 :
    (List.range 24).all (fun i => let s := i + 216; computeShapeTableB s == getShapeTableFast s) = true := by
  decide +kernel

private theorem shapeTablesData_eq_2_2 :
    (List.range 24).all (fun i => let s := i + 240; computeShapeTableB s == getShapeTableFast s) = true := by
  decide +kernel

private theorem shapeTablesData_eq_2_3 :
    (List.range 24).all (fun i => let s := i + 264; computeShapeTableB s == getShapeTableFast s) = true := by
  decide +kernel

theorem shapeTablesData_eq_2 :
    (List.range 96).all (fun i => let s := i + 192; computeShapeTableB s == getShapeTableFast s) = true := by
  have h01 : (List.range 48).all (fun i => let s := i + 192; computeShapeTableB s == getShapeTableFast s) = true := by
    refine list_all_range_split (fun i => computeShapeTableB (i + 192) == getShapeTableFast (i + 192)) 24 24 shapeTablesData_eq_2_0 ?_
    simpa [Nat.add_assoc] using shapeTablesData_eq_2_1
  have h23 : (List.range 48).all (fun i => let s := i + 240; computeShapeTableB s == getShapeTableFast s) = true := by
    refine list_all_range_split (fun i => computeShapeTableB (i + 240) == getShapeTableFast (i + 240)) 24 24 shapeTablesData_eq_2_2 ?_
    simpa [Nat.add_assoc] using shapeTablesData_eq_2_3
  refine list_all_range_split (fun i => computeShapeTableB (i + 192) == getShapeTableFast (i + 192)) 48 48 h01 ?_
  simpa [Nat.add_assoc] using h23

theorem shapeTablesData_deg_lt_70_2 :
    (List.range 96).all (fun i =>
      let s := i + 192
      (getShapeTableFast s).all fun (_, p) => p.all fun x => decide (x.1 < 70)) = true := by
  decide +kernel

end C9aShannon.AggKernel
