import Init.Classical

axiom NSet : Type
axiom NIn : NSet → NSet → Prop
infix:70 " ∈ " => NIn

axiom Aeq: ∀a b : NSet, a = b <-> ∀x, x ∈ a <-> (x ∈ b)


-- variable {Subset : NSet -> NSet -> Prop}
axiom Subset : NSet → NSet → Prop
infix:70 " ⊆ " => Subset

axiom Asub: ∀a b : NSet, a ⊆ b <-> ∀x, (x ∈ a -> x ∈ b)

axiom ProperSubset : NSet -> NSet -> Prop
-- macro a:term " ⊂ " b:term : term => `(ProperSubset $a $b)
infix:70 " ⊂ " => ProperSubset
axiom Apsub: ∀a b : NSet, a ⊂ b <-> (a ⊆ b ∧ ¬(a = b))

axiom EmptySet : NSet
macro "∅" : term => `(EmptySet)
axiom Aempty : ∀x, ¬ (x ∈ ∅)


def Disj (a b: NSet) := ∀ x, ((x ∈ a) -> ¬(x ∈ b)) /\ ((x ∈ b) -> ¬(x ∈ a))

theorem Subset_refl (a: NSet): Subset a a := by
  apply (Iff.mpr (Asub a a))
  simp

theorem Empty_Subset (a: NSet): ∅ ⊆ a := by
  apply (Iff.mpr (Asub ∅ a))
  intro x xin
  apply (False.elim (Aempty x xin))

theorem Subset_antisym (a b: NSet): a ⊆ b -> b ⊆ a -> a = b := by
  intro a_sub_b b_sub_a
  apply ((Aeq a b).mpr)
  intro x
  apply Iff.intro
  case mp  => apply ((Asub a b).mp a_sub_b)
  case mpr => apply ((Asub b a).mp b_sub_a)

theorem Empty_uniq (a: NSet): a = ∅ <-> ∀ x, ¬(x ∈ a) := by
  apply Iff.intro
  case mp =>
    intro aine x
    rw [aine]
    exact (Aempty x)
  case mpr =>
    intro nxina
    apply (Aeq a ∅).mpr
    intro x
    apply Iff.intro
    case mp =>
      intro xina
      exact (False.elim (nxina x xina))
    case mpr =>
      intro xine
      exact (False.elim (Aempty x xine))

theorem Disj_sym (a b: NSet): Disj a b <-> Disj b a := by
  simp [Disj]
  apply Iff.intro <;> simp_all

theorem Disj_prop (a b: NSet): Disj a b <-> ∀ x, x ∈ a -> ¬(x ∈ b) := by
  unfold Disj
  apply Iff.intro <;> simp_all
  case mpr =>
    intro xa_to_nxb x xb xa
    have xb_to_false : ¬x ∈ b := xa_to_nxb x xa
    exact (xb_to_false xb)


-- Axiom of Separation

axiom Separate : (NSet → Prop) → NSet
notation "{ " x " | " P " }" => Separate (fun x => P)
axiom Asep: ∀y (P : NSet → Prop), y ∈ { x | P x } <-> P y

theorem eq_Separate (a: NSet): a = { x | x ∈ a } := by
  apply (Aeq a ({ x | x ∈ a })).mpr
  intro x
  rw [Asep]


-- Definition 1.1.2. Power Set
noncomputable def NPow (a: NSet): NSet := { x | x ⊆ a }

-- Definition 1.1.3.
noncomputable def NUnion (a b: NSet) := { x | x ∈ a \/ x ∈ b }
infixl:50 " ∪ " => NUnion

noncomputable def Intr (a b: NSet) := { x | x ∈ a /\ x ∈ b }
infixl:45 " ∩ " => Intr

noncomputable def Diff (a b: NSet) := { x | x ∈ a /\ ¬(x ∈ b) }
infix:40 " \\ " => Diff
-- End Definition 1.1.3.

theorem Disj_by_Intr (a b: NSet): Disj a b <-> (a ∩ b) = ∅ := by
  rw [Disj]
  apply Iff.intro
  case mp =>
    intro disj
    rw [Intr, Aeq]
    intro x
    apply Iff.intro
    case mp =>
      intro xin
      let disjx := disj x
      let anb := (Asep x (fun x => x ∈ a ∧ x ∈ b)).mp xin
      let ninb := disjx.left anb.left
      let xinb := anb.right
      contradiction
    case mpr =>
      intro xine
      exfalso
      exact (Aempty x xine)
  case mpr =>
    intro assm x
    rw [Intr, Aeq] at assm
    let assm1 := assm x
    rw [(Asep x fun x => x ∈ a ∧ x ∈ b)] at assm1
    apply And.intro
    case left =>
      intro xina xinb
      let xine := assm1.mp ⟨xina, xinb⟩
      exact (Aempty x xine)
    case right =>
      intro xinb xina
      let xine := assm1.mp ⟨xina, xinb⟩
      exact (Aempty x xine)
