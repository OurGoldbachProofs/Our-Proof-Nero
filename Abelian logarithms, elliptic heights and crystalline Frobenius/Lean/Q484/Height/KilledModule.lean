import Q484.Height.VectorTorsion

namespace Q484.Height

variable (N : ℕ) (E : Type*) [AddCommGroup E]

/-- The canonical module structure on the subgroup killed by N. -/
abbrev killedByModule : Module (ZMod N) (killedBy N E) :=
  AddCommGroup.zmodModule (fun x => by
    apply Subtype.ext
    exact x.property)

end Q484.Height

