module

public import C9a.AggKernelCommon

@[expose] public section

namespace C9aShannon.AggKernel

open C9aShannon.AggData C9aShannon.AggIndexData

private def aggPred_7 (br : AggBucket × C9a.Bilateral.ListingRow) : Bool :=
  sumBucketBilinear br.1.sig br.1.bins == (br.2.valV, br.2.needs)

private theorem all_1045_agg_ok_7_a :
    (((aggBuckets.drop 915).take 65).zip ((C9a.Bilateral.allListingRows.drop 915).take 65)).all (aggPred_7) = true := by
  decide +kernel

private theorem all_1045_agg_ok_7_b :
    (((aggBuckets.drop (915 + 65)).take 65).zip ((C9a.Bilateral.allListingRows.drop (915 + 65)).take 65)).all (aggPred_7) = true := by
  decide +kernel

theorem all_1045_agg_ok_7 :
    (((aggBuckets.drop 915).take 130).zip ((C9a.Bilateral.allListingRows.drop 915).take 130)).all (fun (b, r) =>
      sumBucketBilinear b.sig b.bins == (r.valV, r.needs)) = true := by
  have hsz : 130 = 65 + 65 := rfl
  rw [hsz]
  have h := list_all_zip_slice_split aggPred_7 aggBuckets C9a.Bilateral.allListingRows 915 65 65 all_1045_agg_ok_7_a all_1045_agg_ok_7_b
  rw [List.all_eq_true] at h ⊢
  intro ⟨b, r⟩ hx
  exact h (b, r) hx

end C9aShannon.AggKernel
