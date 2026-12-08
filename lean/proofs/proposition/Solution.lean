-- trureturing-ref: e06a13acafb2078b0f9de23b9d7aeb845b287ea0
import Target
import D5.S3.Combinatorics.Permutation.Cayley.Song1212

private theorem empty_profile_weight (d : song1212Profile 0) : song1212Weight d = 1 := by
  classical
  let w : song1212Augmented 0 0 :=
    ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun h => Fin.elim0 h.choose, fun {i} => Fin.elim0 i⟩
  have hd : song1212WordProfile w.val.val = d := by
    apply Subtype.ext
    funext b
    exact (Nat.eq_zero_of_le_zero ((song1212WordProfile w.val.val).prop.1 b)).trans
      (Nat.eq_zero_of_le_zero (d.prop.1 b)).symm
  let _ : Unique (song1212ProfileFiber 0 d) :=
    { default := ⟨w, hd⟩
      uniq := fun _ => Subtype.ext (Subtype.ext (Subtype.ext (funext fun i => Fin.elim0 i))) }
  simp [song1212Weight, Nat.card_eq_fintype_card]

theorem wishpool_solution.{u} : wishpool_target_prop.{u} := by
  open D5.S3.Combinatorics.Permutation.Cayley.Song1212 in
  exact ⟨result.{u}.1, result.{u}.2.1, empty_profile_weight, profile_recurrence, weight_recurrence,
    rfl, primitive_count_fibers, general_count_zero, binomial_transform, derivative_identity,
    integral_identity⟩
