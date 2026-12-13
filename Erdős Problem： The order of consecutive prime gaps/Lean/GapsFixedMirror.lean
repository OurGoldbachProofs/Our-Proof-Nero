import GapsFixedPattern
namespace Gaps.Fixed

def fromSet {K : ℕ} (rev : Bool) (S : Finset (Fin K)) :=
  Finset.univ.filter (fun x => orient rev x ∈ S)

def Mirror {K : ℕ} (rev : Bool) (U H : Fin K → ℕ) : Prop :=
  ∀ i j, i < j → U j - U i =
    if rev then H (orient rev i) - H (orient rev j)
    else H (orient rev j) - H (orient rev i)

end Gaps.Fixed
