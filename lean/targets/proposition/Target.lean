import Mathlib.Order.Hom.PowersetCard
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Order.Hom.WithTopBot
import Mathlib.Order.SuccPred.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.PowerSeries.Exp

/-!
Sebastian Song, arXiv:2612.04388v1 §10.2, Problem 10.3 and the 1212
component of Problem 10.2. The structural formulation uses a crossing
profile after deletion of the minimum and the derivative form of (25).
-/

open scoped BigOperators PowerSeries Nat

universe u v
variable {X Y A : Type*}

/-- The scattered pattern with alternating smaller and larger ranks. -/
def song1212Avoids [LT X] [LT A] (w : X → A) : Prop :=
  ¬ ∃ i j r s, i < j ∧ j < r ∧ r < s ∧ w i = w r ∧ w j = w s ∧ w i < w j

/-- The augmented primitive convention, including the unique empty ranked word. -/
def song1212NoFlats [Preorder X] (w : X → A) : Prop :=
  ∀ ⦃i j⦄, i ⋖ j → w i ≠ w j


/-- The profile of an ordered word on a finite ordinal. -/
noncomputable def song1212CrossingProfile {n : ℕ} (w : Fin n → A) (b : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n =>
    i.val < b ∧ ∃ j : Fin n, b ≤ j.val ∧ w i = w j).sup fun i => i.val + 1

/-- A positive position is shifted if it is at or to the right of the copied letter. -/
def song1212RightShift (t x : ℕ) : ℕ := if t ≤ x then x + 1 else x

/-- Compute the profile after duplication, with no reference to the old letters. -/
def song1212DuplicateProfile (d : ℕ → ℕ) (t b : ℕ) : ℕ :=
  if b < t then d b else if b = t then t else song1212RightShift t (d (b - 1))

/-- Repeating letters along a monotone surjection preserves 1212 avoidance.
This applies to duplication and to expansion by arbitrary positive runs. -/
theorem song1212Avoids_comp_iff [LinearOrder X] [LinearOrder Y] [Preorder A]
    (w : X → A) (f : Y → X) (hm : Monotone f) (hs : Function.Surjective f) :
    song1212Avoids (w ∘ f) ↔ song1212Avoids w := by
  constructor
  · rintro h ⟨i, j, r, s, hij, hjr, hrs, h₁, h₂, h₃⟩
    obtain ⟨i', rfl⟩ := hs i
    obtain ⟨j', rfl⟩ := hs j
    obtain ⟨r', rfl⟩ := hs r
    obtain ⟨s', rfl⟩ := hs s
    have liftLt {a b : Y} (h : f a < f b) : a < b :=
      lt_of_not_ge fun hab => h.not_ge (hm hab)
    exact h ⟨i', j', r', s', liftLt hij, liftLt hjr, liftLt hrs, h₁, h₂, h₃⟩
  · rintro h ⟨i, j, r, s, hij, hjr, hrs, h₁, h₂, h₃⟩
    change w (f i) = w (f r) at h₁
    change w (f j) = w (f s) at h₂
    change w (f i) < w (f j) at h₃
    have dropLt {a b : Y} (hab : a < b) (hn : w (f a) ≠ w (f b)) :
        f a < f b := lt_of_le_of_ne (hm hab.le) (fun ha => hn (congrArg w ha))
    exact h ⟨f i, f j, f r, f s, dropLt hij h₃.ne, dropLt hjr (by rw [← h₁]; exact h₃.ne'),
      dropLt hrs (by rw [← h₁, ← h₂]; exact h₃.ne), h₁, h₂, h₃⟩

-- The mask records new minima. Its complement records the old positions.
abbrev song1212Mask (p s : ℕ) := Set.powersetCard (Fin (p + s)) s

noncomputable def song1212NewPos {p s : ℕ} (m : song1212Mask p s) : Fin s ↪o Fin (p + s) :=
  Set.powersetCard.ofFinEmbEquiv.symm m

noncomputable def song1212OldPos {p s : ℕ} (m : song1212Mask p s) : Fin p ↪o Fin (p + s) :=
  let h : m.valᶜ.card = p := by
    rw [Finset.card_compl, Fintype.card_fin, m.prop]
    omega
  let e := (Fin.castOrderIso h.symm).trans (m.valᶜ.orderIsoOfFin rfl)
  OrderEmbedding.ofStrictMono (fun i => (e i).val) (fun _ _ hij => e.strictMono hij)

/-- The number of old positions before the indicated new minimum. -/
noncomputable def song1212Gaps {p s : ℕ} (m : song1212Mask p s) (i : Fin s) : ℕ :=
  (song1212NewPos m i).val - i.val

/-- Each cut pulls back to the number of old positions at or before it. -/
noncomputable def song1212OldCut {p s : ℕ} (m : song1212Mask p s) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin p => (song1212OldPos m i).val < c).card

/-- Move a positive old position to its new position. The sentinel is fixed. -/
noncomputable def song1212Relocate {p s : ℕ} (m : song1212Mask p s) (x : ℕ) : ℕ :=
  if h : 0 < x ∧ x ≤ p then (song1212OldPos m ⟨x - 1, by omega⟩).val + 1 else 0

/-- The contribution from the inserted minima is the last one on the left,
provided there is also one on the right. -/
noncomputable def song1212MinContribution {p s : ℕ} (m : song1212Mask p s) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin s => (song1212NewPos m i).val < c ∧
    ∃ j : Fin s, c ≤ (song1212NewPos m j).val).sup fun i => (song1212NewPos m i).val + 1

/-- The insertion transition acts on the old numerical profile and the mask. -/
noncomputable def song1212InsertProfile {p s : ℕ} (m : song1212Mask p s) (d : ℕ → ℕ) (c : ℕ) : ℕ :=
  max (song1212Relocate m (d (song1212OldCut m c))) (song1212MinContribution m c)

/-- A gap move chooses the first gap and distinct later gaps with weak bounds.
The increasing gap list records the selected gaps exactly once. -/
def song1212GapMove (p s : ℕ) (a : Fin s) (d : ℕ → ℕ) :=
  {m : song1212Mask p s // StrictMono (song1212Gaps m) ∧
    ∀ b : Fin s, a < b → d (song1212Gaps m b) ≤ (song1212Gaps m a)}

/-- A split move marks the letter to duplicate and chooses later gaps with strict
bounds. A gap after the two copies has old index one less than its doubled index. -/
def song1212SplitMove (p s : ℕ) (a : Fin s) (d : ℕ → ℕ) :=
  Σ t : Fin p, {m : song1212Mask (p + 1) s // StrictMono (song1212Gaps m) ∧
    (song1212Gaps m a) = t.val + 1 ∧ ∀ b : Fin s, a < b →
      t.val + 1 ≤ (song1212Gaps m b) - 1 ∧ d ((song1212Gaps m b) - 1) < t.val + 1}

/-- Apply an ordinary move using only the initial profile. -/
noncomputable def song1212GapTransition {p s : ℕ} {a : Fin s} {d : ℕ → ℕ}
    (m : song1212GapMove p s a d) : ℕ → ℕ :=
  song1212InsertProfile m.val d

/-- Apply a split move using only the initial profile. -/
noncomputable def song1212SplitTransition {p s : ℕ} {a : Fin s} {d : ℕ → ℕ}
    (m : song1212SplitMove p s a d) : ℕ → ℕ :=
  song1212InsertProfile m.2.val (song1212DuplicateProfile d (m.1.val + 1))

variable {U : Type u} {V : Type v} [LinearOrder U] [LinearOrder V]

/-- A word uses every rank of the initial alphabet. -/
abbrev song1212RankedWord (U : Type*) (k : ℕ) :=
  {w : U → Fin k // Function.Surjective w}

abbrev song1212GeneralOn (U : Type*) [LinearOrder U] (k : ℕ) :=
  {w : song1212RankedWord U k // song1212Avoids w.val}

/-- Positive degree gives primitive words. The empty word is the recursive seed. -/
abbrev song1212AugmentedOn (U : Type*) [LinearOrder U] (k : ℕ) :=
  {w : song1212RankedWord U k // song1212Avoids w.val ∧ song1212NoFlats w.val}

abbrev song1212Augmented (n k : ℕ) := song1212AugmentedOn (Fin n) k
abbrev song1212General (n k : ℕ) := song1212GeneralOn (Fin n) k

/-- Numerical states have finitely many possible values at each of the finitely
many gaps. The array is extended by zero outside the word. -/
def song1212Profile (n : ℕ) :=
  {d : ℕ → ℕ // (∀ b, d b ≤ n) ∧ ∀ b, n < b → d b = 0}

instance {n : ℕ} : Finite (song1212Profile n) := by
  let f (d : song1212Profile n) (i : Fin (n + 1)) : Fin (n + 1) :=
    ⟨d.val i.val, Nat.lt_succ_of_le (d.prop.1 i.val)⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  funext b
  by_cases hb : b < n + 1
  · exact congrArg Fin.val (congrFun h ⟨b, hb⟩)
  · rw [x.prop.2 b (by omega), y.prop.2 b (by omega)]

noncomputable instance {n : ℕ} : Fintype (song1212Profile n) := Fintype.ofFinite _

instance {n k : ℕ} : Finite (song1212Augmented n k) := inferInstanceAs (Finite {w :
  {f : Fin n → Fin k // Function.Surjective f} // song1212Avoids w.val ∧ song1212NoFlats w.val})

theorem song1212Profile_le_iff {n : ℕ} (w : Fin n → A) (b a : ℕ) :
    song1212CrossingProfile w b ≤ a ↔
      ∀ i j : Fin n, i.val < b → b ≤ j.val → w i = w j → i.val + 1 ≤ a := by
  classical
  unfold song1212CrossingProfile
  simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i j hi hj he => h i ⟨hi, j, hj, he⟩,
    fun h i ⟨hi, j, hj, he⟩ => h i j hi hj he⟩

/-- The bounded profile of a word, with zero beyond the final gap. -/
noncomputable def song1212WordProfile {n : ℕ} {A : Type*} (w : Fin n → A) : song1212Profile n :=
  ⟨song1212CrossingProfile w,
    fun b => (song1212Profile_le_iff w b n).2 (fun i _ _ _ _ => i.isLt),
    fun b hb => Nat.eq_zero_of_le_zero ((song1212Profile_le_iff w b 0).2
      (fun _ j _ hj _ => (Nat.not_lt_of_ge hj (Nat.lt_trans j.isLt hb)).elim))⟩

/-- The profile fiber at exact alphabet size. -/
def song1212ProfileFiber {n : ℕ} (k : ℕ) (d : song1212Profile n) :=
  {w : song1212Augmented n k // song1212WordProfile w.val.val = d}

instance {n k : ℕ} {d : song1212Profile n} : Finite (song1212ProfileFiber k d) := by
  unfold song1212ProfileFiber
  infer_instance

/-- A chosen number of minima is positive and at most the degree. -/
abbrev song1212PositiveCut (n : ℕ) := {s : Fin (n + 1) // 0 < s.val}

instance {n : ℕ} : Fintype (song1212PositiveCut n) := inferInstance

def song1212First {s : ℕ} (hs : 0 < s) : Fin s := ⟨0, hs⟩

def song1212SplitParents (p s k : ℕ) (a : Fin s) : Type :=
  match p with
  | 0 => Empty
  | p + 1 => Σ w : song1212Augmented p k, song1212SplitMove p s a (song1212CrossingProfile w.val.val)

/-- The gap branch carries a primitive parent at the reduced length. The split
branch carries a primitive parent one position shorter. -/
def song1212MoveParts (p s k : ℕ) (a : Fin s) : Type :=
  (Σ w : song1212Augmented p k, song1212GapMove p s a (song1212CrossingProfile w.val.val)) ⊕ song1212SplitParents p s k a

/-- Sums over source profiles with one summand per move that lands in the prescribed
profile. The first displayed sum is the gap branch, the second the split branch. -/
noncomputable def song1212GapWeight (p s k : ℕ) (a : Fin s) (d : ℕ → ℕ) : ℕ :=
  ∑ e : song1212Profile p, Nat.card (song1212ProfileFiber k e) *
    Nat.card {m : song1212GapMove p s a e.val // song1212GapTransition m = d}

noncomputable def song1212SplitWeight (p s k : ℕ) (a : Fin s) (d : ℕ → ℕ) : ℕ :=
  match p with
  | 0 => 0
  | p + 1 => ∑ e : song1212Profile p, Nat.card (song1212ProfileFiber k e) *
      Nat.card {m : song1212SplitMove p s a e.val // song1212SplitTransition m = d}

/-- A profile weight sums the exact alphabet sizes of its words. -/
noncomputable def song1212Weight {n : ℕ} (d : song1212Profile n) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.card (song1212ProfileFiber k d)

noncomputable def song1212AllSplitWeight (p s : ℕ) (a : Fin s) (d : ℕ → ℕ) : ℕ :=
  match p with
  | 0 => 0
  | p + 1 => ∑ e : song1212Profile p, song1212Weight e *
      Nat.card {x : song1212SplitMove p s a e.val // song1212SplitTransition x = d}

/-- The sum of all fiber weights gives the total in each positive degree.
The zero-degree seed is excluded from the primitive count. -/
noncomputable def song1212PrimitiveCount (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∑ k ∈ Finset.range (n + 1), Nat.card (song1212Augmented n k)

/-- The general count includes the unique empty word. -/
noncomputable def song1212GeneralCount (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.card (song1212General n k)

private def song1212TransportSurj {k : ℕ} (e : U ≃o V) :
    song1212RankedWord U k ≃ song1212RankedWord V k where
  toFun w := ⟨w.val ∘ e.symm, w.prop.comp e.symm.surjective⟩
  invFun w := ⟨w.val ∘ e, w.prop.comp e.surjective⟩
  left_inv w := Subtype.ext (funext fun i => congrArg w.val (e.symm_apply_apply i))
  right_inv w := Subtype.ext (funext fun i => congrArg w.val (e.apply_symm_apply i))

/-- Increasing relabeling of a general avoider. -/
def song1212TransportGeneral {k : ℕ} (e : U ≃o V) : song1212GeneralOn U k ≃ song1212GeneralOn V k :=
  (song1212TransportSurj e).subtypeEquiv fun w =>
    (song1212Avoids_comp_iff w.val _ e.symm.monotone e.symm.surjective).symm

/-- Increasing relabeling of a primitive or empty avoider. -/
def song1212TransportAugmented {k : ℕ} (e : U ≃o V) : song1212AugmentedOn U k ≃ song1212AugmentedOn V k :=
  (song1212TransportSurj e).subtypeEquiv (fun w => by
    change (song1212Avoids w.val ∧ song1212NoFlats w.val) ↔
      (song1212Avoids (w.val ∘ e.symm) ∧ song1212NoFlats (w.val ∘ e.symm))
    refine and_congr (song1212Avoids_comp_iff _ _ e.symm.monotone e.symm.surjective).symm ?_
    constructor
    · intro h i j hij
      exact h ((apply_covBy_apply_iff e.symm).2 hij)
    · intro h i j hij hEq
      exact h ((apply_covBy_apply_iff e).2 hij) (by simpa using hEq))

/-- The rank description of moves for a chain of degree `n`. -/
abbrev song1212ChainParts (n k : ℕ) :=
  Σ s : song1212PositiveCut n, song1212MoveParts (n - s.val.val) s.val.val k (song1212First s.prop)

/-- Relabel the ranked move data by retaining every position's order rank. -/
def song1212TransportParts [Fintype U] [Fintype V] {k : ℕ} (e : U ≃o V) :
    song1212ChainParts (Fintype.card U) k ≃ song1212ChainParts (Fintype.card V) k :=
  Equiv.cast (congrArg (fun n => song1212ChainParts n k) (Fintype.card_congr e.toEquiv))

/-- The run-start subset carries a primitive derivative on its induced order.
The complement admits exactly one set structure. -/
abbrev song1212DerivativeParts (U : Type*) [LinearOrder U] (k : ℕ) :=
  Σ S : Finset U, song1212AugmentedOn (WithBot (↥S)) k

private def song1212RelabelSubset (e : U ≃o V) (S : Finset U) :
    (↥S) ≃o (↥(S.map e.toEquiv.toEmbedding)) where
  toFun x := ⟨e x.val, Finset.mem_map.mpr ⟨x.val, x.prop, rfl⟩⟩
  invFun y := ⟨e.symm y.val, by
    obtain ⟨x, hx, he⟩ := Finset.mem_map.mp y.prop
    have hy : e x = y.val := he
    rw [← hy, e.symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_rel_iff'

/-- Move each run-start label and the primitive derivative it carries. -/
def song1212TransportDerivativeParts [Fintype U] [Fintype V] {k : ℕ} (e : U ≃o V)
    (x : song1212DerivativeParts U k) : song1212DerivativeParts V k :=
  ⟨x.1.map e.toEquiv.toEmbedding, song1212TransportAugmented (song1212RelabelSubset e x.1).withBotCongr x.2⟩

/-- The EGF of a sequence of finite counts. -/
def song1212Egf (a : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ) / (n ! : ℚ)

/-- Antiderivative of a rational formal power series whose degree-zero coefficient is zero. -/
noncomputable def song1212IntegralZero (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun
    | 0 => 0
    | n + 1 => PowerSeries.coeff n f / (n + 1 : ℚ))

def wishpool_target_prop : Prop :=
  -- A minimum exists at positive exact rank, so the domain is nonempty.
  (∃ eliminate : (U : Type u) → [LinearOrder U] → [Fintype U] → (k : ℕ) →
      song1212AugmentedOn U (k + 1) ≃ song1212ChainParts (Fintype.card U) k,
    ∀ (U V : Type u) [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
      (e : U ≃o V) (k : ℕ) (w : song1212AugmentedOn U (k + 1)),
      eliminate V k (song1212TransportAugmented e w) = song1212TransportParts e (eliminate U k w)) ∧
  -- The adjoined song1212First position makes each primitive word nonempty here too.
  (∃ runs : (U : Type u) → [LinearOrder U] → [Fintype U] → (k : ℕ) →
      song1212GeneralOn (WithBot U) k ≃ song1212DerivativeParts U k,
    ∀ (U V : Type u) [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
      (e : U ≃o V) (k : ℕ) (w : song1212GeneralOn (WithBot U) k),
      runs V k (song1212TransportGeneral e.withBotCongr w) =
        song1212TransportDerivativeParts e (runs U k w)) ∧
  (∀ d : song1212Profile 0, song1212Weight d = 1) ∧
  (∀ n k : ℕ, ∀ d : song1212Profile n,
    Nat.card (song1212ProfileFiber (k + 1) d) = ∑ s : song1212PositiveCut n, (
      song1212GapWeight (n - s.val.val) s.val.val k (song1212First s.prop) d.val +
        song1212SplitWeight (n - s.val.val) s.val.val k (song1212First s.prop) d.val)) ∧
  (∀ (n : ℕ), 0 < n → ∀ d : song1212Profile n,
    song1212Weight d = ∑ s : song1212PositiveCut n, (
      (∑ e : song1212Profile (n - s.val.val), song1212Weight e *
        Nat.card {m : song1212GapMove (n - s.val.val) s.val.val (song1212First s.prop) e.val //
          song1212GapTransition m = d.val}) +
      song1212AllSplitWeight (n - s.val.val) s.val.val (song1212First s.prop) d.val)) ∧
  song1212PrimitiveCount 0 = 0 ∧
  (∀ n : ℕ, 0 < n → song1212PrimitiveCount n = ∑ d : song1212Profile n, song1212Weight d) ∧
  song1212GeneralCount 0 = 1 ∧
  (∀ n : ℕ, song1212GeneralCount (n + 1) =
    ∑ j ∈ Finset.range (n + 1), n.choose j * song1212PrimitiveCount (j + 1)) ∧
  d⁄dX (song1212Egf song1212GeneralCount) = PowerSeries.exp ℚ * d⁄dX (song1212Egf song1212PrimitiveCount) ∧
  song1212Egf song1212GeneralCount = 1 + song1212IntegralZero (PowerSeries.exp ℚ * d⁄dX (song1212Egf song1212PrimitiveCount))
