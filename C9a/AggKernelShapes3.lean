module

public import C9a.AggKernelCommon

@[expose] public section

namespace C9aShannon.AggKernel

open C9aShannon

private theorem shapeTablesData_eq_3_0 :
    (List.range 24).all (fun i => let s := i + 288; computeShapeTableB s == getShapeTableFast s) = true := by
  decide +kernel

private theorem shapeTablesData_eq_3_1 :
    (List.range 24).all (fun i => let s := i + 312; computeShapeTableB s == getShapeTableFast s) = true := by
  decide +kernel

private theorem shapeTablesData_eq_3_2 :
    (List.range 24).all (fun i => let s := i + 336; computeShapeTableB s == getShapeTableFast s) = true := by
  decide +kernel

private theorem shapeTablesData_eq_3_3 :
    (List.range 24).all (fun i => let s := i + 360; computeShapeTableB s == getShapeTableFast s) = true := by
  decide +kernel

theorem shapeTablesData_eq_3 :
    (List.range 96).all (fun i => let s := i + 288; computeShapeTableB s == getShapeTableFast s) = true := by
  have h01 : (List.range 48).all (fun i => let s := i + 288; computeShapeTableB s == getShapeTableFast s) = true := by
    refine list_all_range_split (fun i => computeShapeTableB (i + 288) == getShapeTableFast (i + 288)) 24 24 shapeTablesData_eq_3_0 ?_
    simpa [Nat.add_assoc] using shapeTablesData_eq_3_1
  have h23 : (List.range 48).all (fun i => let s := i + 336; computeShapeTableB s == getShapeTableFast s) = true := by
    refine list_all_range_split (fun i => computeShapeTableB (i + 336) == getShapeTableFast (i + 336)) 24 24 shapeTablesData_eq_3_2 ?_
    simpa [Nat.add_assoc] using shapeTablesData_eq_3_3
  refine list_all_range_split (fun i => computeShapeTableB (i + 288) == getShapeTableFast (i + 288)) 48 48 h01 ?_
  simpa [Nat.add_assoc] using h23

theorem shapeTablesData_deg_lt_70_3 :
    (List.range 96).all (fun i =>
      let s := i + 288
      (getShapeTableFast s).all fun (_, p) => p.all fun x => decide (x.1 < 70)) = true := by
  decide +kernel

end C9aShannon.AggKernel
