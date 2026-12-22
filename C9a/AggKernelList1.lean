module

public import C9a.AggKernelCommon

@[expose] public section

namespace C9aShannon.AggKernel

open C9aShannon.AggData C9aShannon.AggIndexData

private def aggPred_1 (br : AggBucket × C9a.Bilateral.ListingRow) : Bool :=
  sumBucketBilinear br.1.sig br.1.bins == (br.2.valV, br.2.needs)

private theorem all_1045_agg_ok_1_a :
    (((aggBuckets.drop 131).take 65).zip ((C9a.Bilateral.allListingRows.drop 131).take 65)).all (aggPred_1) = true := by
  decide +kernel

private theorem all_1045_agg_ok_1_b :
    (((aggBuckets.drop (131 + 65)).take 66).zip ((C9a.Bilateral.allListingRows.drop (131 + 65)).take 66)).all (aggPred_1) = true := by
  decide +kernel

theorem all_1045_agg_ok_1 :
    (((aggBuckets.drop 131).take 131).zip ((C9a.Bilateral.allListingRows.drop 131).take 131)).all (fun (b, r) =>
      sumBucketBilinear b.sig b.bins == (r.valV, r.needs)) = true := by
  have hsz : 131 = 65 + 66 := rfl
  rw [hsz]
  have h := list_all_zip_slice_split aggPred_1 aggBuckets C9a.Bilateral.allListingRows 131 65 66 all_1045_agg_ok_1_a all_1045_agg_ok_1_b
  rw [List.all_eq_true] at h ⊢
  intro ⟨b, r⟩ hx
  exact h (b, r) hx

end C9aShannon.AggKernel
