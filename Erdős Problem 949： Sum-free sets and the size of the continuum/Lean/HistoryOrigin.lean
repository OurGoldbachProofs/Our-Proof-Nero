import HistoryEmbedding

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α]
    {I X Y : Frame α}

/-- An original mixed point remains inside an exact copy of the initial spectrum. -/
def Original (I X : Frame α) (src : X.coord → I.coord) (side : I.coord → Option Bool)
    (w : X.coord → ℚ) : Prop :=
  ∃ e : Embedding I X src, ∃ t ∈ I.spectrum, Mixed side t ∧ w = e.send t

/-- A fork has two copies of a single original mixed centre. Corresponding
    heights remain equal, but absolute ordinal heights may be relabelled. -/
def Fork (I X : Frame α) (src : X.coord → I.coord) (side : I.coord → Option Bool)
    (w : X.coord → ℚ) : Prop :=
  ∃ e f : Embedding I X src, ∃ p j U, Danger I p j U ∧ Mixed side p ∧
    e.f j ≠ f.f j ∧
    (∀ i, I.ht i ≤ rank I.ht I.pair (active U) → e.f i = f.f i) ∧
    (∀ i, X.ht (e.f i) = X.ht (f.f i)) ∧
    (∀ i k, e.f i ≠ f.f i → X.ht (e.f k) ≤ rank X.ht X.pair {e.f i,f.f i}) ∧
    (w = e.send p + f.send p ∨ w = -(e.send p + f.send p))

def MixedOrigin (I X : Frame α) (src : X.coord → I.coord) (side : I.coord → Option Bool)
    (w : X.coord → ℚ) : Prop :=
  Original I X src side w ∨ Fork I X src side w

def HasOrigins (I X : Frame α) (src : X.coord → I.coord) (side : I.coord → Option Bool) : Prop :=
  ∀ w ∈ X.spectrum, Mixed (side ∘ src) w → MixedOrigin I X src side w

def Located (I X : Frame α) (src : X.coord → I.coord) (side : I.coord → Option Bool) : Prop :=
  ∀ p j U, Danger X p j U →
    ∀ x y a b, Mix p U x a → Mix p U y b → x-y ∈ X.spectrum →
    (∃ w ∈ tests p U (x-y), Mixed (side ∘ src) w) →
    ∃ e : Embedding I X src, LiftedDanger I X e.f e.send p j U

end E949.History
