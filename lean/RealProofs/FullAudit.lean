import LJ.Allocation
import LJ.Area
import LJ.Atoms
import LJ.Attainment
import LJ.Attraction
import LJ.Binding
import LJ.Block
import LJ.Budget
import LJ.Bulk
import LJ.Cell
import LJ.Cell20
import LJ.Certificates
import LJ.Changes
import LJ.Charges
import LJ.Compact
import LJ.Comparison
import LJ.Compression
import LJ.Contact
import LJ.Coverage
import LJ.Cycles
import LJ.DilationDigits
import LJ.DilationLimit
import LJ.DirectTrial
import LJ.Disk
import LJ.DistanceOptimum
import LJ.Edits
import LJ.Equation20
import LJ.Exact
import LJ.Exterior
import LJ.Extraction
import LJ.Fibres
import LJ.FiniteBulk
import LJ.Forces
import LJ.Front
import LJ.Frozen
import LJ.Gabriel
import LJ.Geometry
import LJ.Grid
import LJ.InnerBody
import LJ.Interval
import LJ.Label
import LJ.LatticeBox
import LJ.LatticeMetric
import LJ.Layer
import LJ.Localization
import LJ.MissingBonds
import LJ.Model
import LJ.Moment
import LJ.MomentTail
import LJ.NearPacking
import LJ.NineShells
import LJ.Noncrossing
import LJ.Normalize
import LJ.NormalizedTrial
import LJ.Orbit
import LJ.Outer
import LJ.Outliers
import LJ.Packing
import LJ.Paper
import LJ.Perturb
import LJ.Physical
import LJ.ProfileBridge
import LJ.Projection
import LJ.Quotient
import LJ.Radius
import LJ.Recovery
import LJ.Rectangle
import LJ.Reduction
import LJ.Rows
import LJ.ScaleEnergy
import LJ.ScaleRoot
import LJ.SecondTail
import LJ.SecondVariation
import LJ.Selection
import LJ.Separation
import LJ.Sequences
import LJ.Series
import LJ.SharpRatio
import LJ.SiteTail
import LJ.Sixfold
import LJ.Spin
import LJ.SpinSum
import LJ.Stress
import LJ.Strips
import LJ.Support
import LJ.SurfaceGain
import LJ.Sweep
import LJ.Tail
import LJ.Tension
import LJ.Thermodynamic
import LJ.TrialPair
import LJ.Triangles
import LJ.TwoBlocks
import LJ.UnitBinding
import LJ.Upper
import LJ.Virial
import LJ.Wedges
import LJ.WindowCore
import GridBridge
import GridConvergence
import BodyMeasure
import LabelMeasure
import JointLebesgue
import RealSelection
import Recovery
import Spectrum
import PackingTable
import Application
import SlopeTable
import SlopeMoment
import SlopeSector
import SlopeTail
import DirectionalCap
import SharpMargin
import RayBarrier
import VacantCount
import RectFrame
import LabelCover
import RectMeasure
import RectangleLower
import RectangleBridge
import ArcKernel
import ArcWitness
import ArcPolynomial
import ArcMass
import ArcRounding
import ArcWidth
import ArcRadial
import ArcDisjoint
import ArcBudget
import ArcPacking
import ContactStrength
import GlueLattice
import GlueCopies
import GlueRim
import GlueCover
import GlueRows
import GlueLocal
import GlueUnion
import GlueCounts
import GlueUpper
import GlueSweep
import GluePath
import GlueLower
import GlueScale
import GlueBridge
import SelectionThree
import PolyFrame
import PolyChoice

#print axioms PlanarLJ.RealCheck.natR_real
#print axioms PlanarLJ.RealCheck.realField
#print axioms PlanarLJ.RealCheck.abs_modR
#print axioms PlanarLJ.RealCheck.limit_iff
#print axioms PlanarLJ.RealCheck.step_int
#print axioms PlanarLJ.RealCheck.integral_step
#print axioms PlanarLJ.RealCheck.step_limit
#print axioms PlanarLJ.RealCheck.regular_integrable
#print axioms PlanarLJ.RealCheck.quad_limit
#print axioms PlanarLJ.RealCheck.quad_value
#print axioms PlanarLJ.RealCheck.distance_bounds
#print axioms PlanarLJ.RealCheck.test_iff
#print axioms PlanarLJ.RealCheck.convex_wulff
#print axioms PlanarLJ.RealCheck.compact_wulff
#print axioms PlanarLJ.RealCheck.crystal_body
#print axioms PlanarLJ.RealCheck.stable_ae
#print axioms PlanarLJ.RealCheck.compact_bound
#print axioms PlanarLJ.RealCheck.weighted_limit
#print axioms PlanarLJ.RealCheck.area_is_volume
#print axioms PlanarLJ.RealCheck.label_stable
#print axioms PlanarLJ.RealCheck.label_values
#print axioms PlanarLJ.RealCheck.label_support
#print axioms PlanarLJ.RealCheck.complex_dist
#print axioms PlanarLJ.RealCheck.phase_complex
#print axioms PlanarLJ.RealCheck.error_regular
#print axioms PlanarLJ.RealCheck.error_limit
#print axioms PlanarLJ.RealCheck.joint_iff
#print axioms PlanarLJ.RealCheck.hd_le
#print axioms PlanarLJ.RealCheck.hd_limit
#print axioms PlanarLJ.RealCheck.interpret
#print axioms PlanarLJ.RealCheck.of_paper_target
#print axioms PlanarLJ.RealCheck.real_selection
#print axioms PlanarLJ.RealCheck.rectangle_of_15_18
#print axioms PlanarLJ.RealCheck.edge_cost
#print axioms PlanarLJ.RealCheck.grid_area
#print axioms PlanarLJ.RealCheck.polygon_of_18
#print axioms PlanarLJ.RealCheck.wave_squares
#print axioms PlanarLJ.RealCheck.cosine_positive
#print axioms PlanarLJ.RealCheck.comparison_of_spectrum
#print axioms PlanarLJ.RealCheck.prefix_best
#print axioms PlanarLJ.RealCheck.path_bound
#print axioms PlanarLJ.RealCheck.dp_cap
#print axioms PlanarLJ.RealCheck.certificate_arithmetic
#print axioms PlanarLJ.RealCheck.packing_of_table
#print axioms PlanarLJ.RealCheck.marginWithVacuum
#print axioms PlanarLJ.RealCheck.equalityWithVacuum
#print axioms PlanarLJ.RealCheck.path_drift
#print axioms PlanarLJ.RealCheck.window_error
#print axioms PlanarLJ.RealCheck.reverse_match
#print axioms PlanarLJ.RealCheck.from_estimates
#print axioms PlanarLJ.RealCheck.slope_totals
#print axioms PlanarLJ.RealCheck.intR_real
#print axioms PlanarLJ.RealCheck.weight_cap
#print axioms PlanarLJ.RealCheck.slope_cap
#print axioms PlanarLJ.RealCheck.chart_interpolate
#print axioms PlanarLJ.RealCheck.chart_bound
#print axioms PlanarLJ.RealCheck.shell_quadratic
#print axioms PlanarLJ.RealCheck.unit_dot
#print axioms PlanarLJ.RealCheck.wedge_tail
#print axioms PlanarLJ.RealCheck.directional_cap
#print axioms PlanarLJ.RealCheck.direction_numeric
#print axioms PlanarLJ.RealCheck.frozen_cap
#print axioms PlanarLJ.RealCheck.tension_cap
#print axioms PlanarLJ.RealCheck.wulff_cap
#print axioms PlanarLJ.RealCheck.circumradius_cap
#print axioms PlanarLJ.RealCheck.cSix_bound
#print axioms PlanarLJ.RealCheck.exterior_price
#print axioms PlanarLJ.RealCheck.exterior_price_body
#print axioms PlanarLJ.RealCheck.sharp_margin
#print axioms PlanarLJ.RealCheck.sharp_margin_body
#print axioms PlanarLJ.RealCheck.deficit_control
#print axioms PlanarLJ.RealCheck.rigidity_at_zero
#print axioms PlanarLJ.RealCheck.law_cut
#print axioms PlanarLJ.RealCheck.finite_cut
#print axioms PlanarLJ.RealCheck.ray_start
#print axioms PlanarLJ.RealCheck.ray_end
#print axioms PlanarLJ.RealCheck.no_pass
#print axioms PlanarLJ.RealCheck.shield
#print axioms PlanarLJ.RealCheck.free_slot
#print axioms PlanarLJ.RealCheck.freeList_mem
#print axioms PlanarLJ.RealCheck.sweep_deficit
#print axioms PlanarLJ.RealCheck.graph_deficit
#print axioms PlanarLJ.RealCheck.loose_sep
#print axioms PlanarLJ.RealCheck.vacant_energy
#print axioms PlanarLJ.RealCheck.vacancy_lower
#print axioms PlanarLJ.RealCheck.coord_apply
#print axioms PlanarLJ.RealCheck.coord_sq
#print axioms PlanarLJ.RealCheck.coord_metric
#print axioms PlanarLJ.RealCheck.coord_sep
#print axioms PlanarLJ.RealCheck.coord_energy
#print axioms PlanarLJ.RealCheck.near_generic
#print axioms PlanarLJ.RealCheck.sx_width
#print axioms PlanarLJ.RealCheck.bond_edge
#print axioms PlanarLJ.RealCheck.proj_plane
#print axioms PlanarLJ.RealCheck.proj_scale
#print axioms PlanarLJ.RealCheck.label_hit
#print axioms PlanarLJ.RealCheck.label_cover
#print axioms PlanarLJ.RealCheck.mem_strip
#print axioms PlanarLJ.RealCheck.strip_area
#print axioms PlanarLJ.RealCheck.strip_compact
#print axioms PlanarLJ.RealCheck.rect_strip
#print axioms PlanarLJ.RealCheck.rect_area
#print axioms PlanarLJ.RealCheck.rect_integrable
#print axioms PlanarLJ.RealCheck.area_cover
#print axioms PlanarLJ.RealCheck.rectangle_side
#print axioms PlanarLJ.RealCheck.finite_rectangle
#print axioms PlanarLJ.RealCheck.unit_perp
#print axioms PlanarLJ.RealCheck.swap_error
#print axioms PlanarLJ.RealCheck.rectangle_two_sides
#print axioms PlanarLJ.RealCheck.rectangle_limit
#print axioms PlanarLJ.RealCheck.rectangle_lower
#print axioms PlanarLJ.RealCheck.rectangle_comparison
#print axioms PlanarLJ.RealCheck.tension_floor
#print axioms PlanarLJ.RealCheck.inner_disk
#print axioms PlanarLJ.RealCheck.join_bands
#print axioms PlanarLJ.RealCheck.verified_arcs
#print axioms PlanarLJ.RealCheck.cubic_add
#print axioms PlanarLJ.RealCheck.cubic_zero
#print axioms PlanarLJ.RealCheck.cub_sound
#print axioms PlanarLJ.RealCheck.density_nonneg
#print axioms PlanarLJ.RealCheck.prim_deriv
#print axioms PlanarLJ.RealCheck.prim_mono
#print axioms PlanarLJ.RealCheck.prim_period
#print axioms PlanarLJ.RealCheck.arc_mono
#print axioms PlanarLJ.RealCheck.arc_pos
#print axioms PlanarLJ.RealCheck.arc_formula
#print axioms PlanarLJ.RealCheck.atan_lower
#print axioms PlanarLJ.RealCheck.tan_chart
#print axioms PlanarLJ.RealCheck.chart_fractions
#print axioms PlanarLJ.RealCheck.tiny_lower
#print axioms PlanarLJ.RealCheck.rad_mono
#print axioms PlanarLJ.RealCheck.ring_pos
#print axioms PlanarLJ.RealCheck.opening_bounds
#print axioms PlanarLJ.RealCheck.small_fits
#print axioms PlanarLJ.RealCheck.massAt_pos
#print axioms PlanarLJ.RealCheck.minor_sound
#print axioms PlanarLJ.RealCheck.credits_sound
#print axioms PlanarLJ.RealCheck.power_line
#print axioms PlanarLJ.RealCheck.radial_majorant
#print axioms PlanarLJ.RealCheck.residual_eval
#print axioms PlanarLJ.RealCheck.band_sound
#print axioms PlanarLJ.RealCheck.bands_sound
#print axioms PlanarLJ.RealCheck.interval_budget
#print axioms PlanarLJ.RealCheck.radial_identity
#print axioms PlanarLJ.RealCheck.radial_xy
#print axioms PlanarLJ.RealCheck.circular_distance
#print axioms PlanarLJ.RealCheck.in_open_disc
#print axioms PlanarLJ.RealCheck.no_arc_overlap
#print axioms PlanarLJ.RealCheck.arc_order
#print axioms PlanarLJ.RealCheck.arc_one_turn
#print axioms PlanarLJ.RealCheck.circle_budget
#print axioms PlanarLJ.RealCheck.fixed_arc
#print axioms PlanarLJ.RealCheck.charged_budget
#print axioms PlanarLJ.RealCheck.score_at_radius
#print axioms PlanarLJ.RealCheck.circular_packing
#print axioms PlanarLJ.RealCheck.packing_radius_eleven
#print axioms PlanarLJ.RealCheck.packing_eleven
#print axioms PlanarLJ.RealCheck.packing_b
#print axioms PlanarLJ.RealCheck.remote_allowance
#print axioms PlanarLJ.RealCheck.full_packing
#print axioms PlanarLJ.RealCheck.contact_packing
#print axioms PlanarLJ.RealCheck.interaction_floor
#print axioms PlanarLJ.RealCheck.parameter_at_distance
#print axioms PlanarLJ.RealCheck.minimizer_separation
#print axioms PlanarLJ.RealCheck.stable_separation
#print axioms PlanarLJ.RealCheck.deletion_margin
#print axioms PlanarLJ.RealCheck.lattice_zsmul
#print axioms PlanarLJ.RealCheck.near_integer
#print axioms PlanarLJ.RealCheck.coord_fst
#print axioms PlanarLJ.RealCheck.lattice_near
#print axioms PlanarLJ.RealCheck.choose_stride
#print axioms PlanarLJ.RealCheck.mem_stripIds
#print axioms PlanarLJ.RealCheck.stripIds_card
#print axioms PlanarLJ.RealCheck.place_inj
#print axioms PlanarLJ.RealCheck.place_d2
#print axioms PlanarLJ.RealCheck.place_pair
#print axioms PlanarLJ.RealCheck.place_lattice
#print axioms PlanarLJ.RealCheck.place_n
#print axioms PlanarLJ.RealCheck.place_y
#print axioms PlanarLJ.RealCheck.relative_copy
#print axioms PlanarLJ.RealCheck.adjacent_copy
#print axioms PlanarLJ.RealCheck.mem_copies
#print axioms PlanarLJ.RealCheck.copy_in
#print axioms PlanarLJ.RealCheck.neighbor_in
#print axioms PlanarLJ.RealCheck.GlueSize.large
#print axioms PlanarLJ.RealCheck.rim_close
#print axioms PlanarLJ.RealCheck.rim_frozen
#print axioms PlanarLJ.RealCheck.near_rim
#print axioms PlanarLJ.RealCheck.between_copies
#print axioms PlanarLJ.RealCheck.copies_sep
#print axioms PlanarLJ.RealCheck.collar_in
#print axioms PlanarLJ.RealCheck.choose_neighbor
#print axioms PlanarLJ.RealCheck.reference_covered
#print axioms PlanarLJ.RealCheck.exterior_covered
#print axioms PlanarLJ.RealCheck.vsum_finset
#print axioms PlanarLJ.RealCheck.vsum_toList
#print axioms PlanarLJ.RealCheck.trim_negative
#print axioms PlanarLJ.RealCheck.attract_unit
#print axioms PlanarLJ.RealCheck.lattice_subrow
#print axioms PlanarLJ.RealCheck.remote_row
#print axioms PlanarLJ.RealCheck.mem_extSites
#print axioms PlanarLJ.RealCheck.ext_row
#print axioms PlanarLJ.RealCheck.ext_sep
#print axioms PlanarLJ.RealCheck.rowDelta_sum
#print axioms PlanarLJ.RealCheck.ext_append
#print axioms PlanarLJ.RealCheck.overlap_cost
#print axioms PlanarLJ.RealCheck.image_row
#print axioms PlanarLJ.RealCheck.row_crude
#print axioms PlanarLJ.RealCheck.row_fine
#print axioms PlanarLJ.RealCheck.image_budget
#print axioms PlanarLJ.RealCheck.fixedCut_pos
#print axioms PlanarLJ.RealCheck.charge_upper
#print axioms PlanarLJ.RealCheck.cell_count
#print axioms PlanarLJ.RealCheck.corner_cap
#print axioms PlanarLJ.RealCheck.corner_total
#print axioms PlanarLJ.RealCheck.ends_total
#print axioms PlanarLJ.RealCheck.charge_sum
#print axioms PlanarLJ.RealCheck.glued_upper
#print axioms PlanarLJ.RealCheck.span_hit
#print axioms PlanarLJ.RealCheck.span_side
#print axioms PlanarLJ.RealCheck.small_shear
#print axioms PlanarLJ.RealCheck.span_lower
#print axioms PlanarLJ.RealCheck.tangent_step
#print axioms PlanarLJ.RealCheck.central_near
#print axioms PlanarLJ.RealCheck.bottom_in
#print axioms PlanarLJ.RealCheck.step_metric
#print axioms PlanarLJ.RealCheck.step_cross
#print axioms PlanarLJ.RealCheck.step_close
#print axioms PlanarLJ.RealCheck.glued_span
#print axioms PlanarLJ.RealCheck.glued_lower
#print axioms PlanarLJ.RealCheck.cell_finite_floor
#print axioms PlanarLJ.RealCheck.cell_inf_floor
#print axioms PlanarLJ.RealCheck.cube_scale
#print axioms PlanarLJ.RealCheck.cube_glue
#print axioms PlanarLJ.RealCheck.cube_loss
#print axioms PlanarLJ.RealCheck.cubic_floor
#print axioms PlanarLJ.RealCheck.cell_tension_floor
#print axioms PlanarLJ.RealCheck.tension_interval
#print axioms PlanarLJ.RealCheck.unit_opp
#print axioms PlanarLJ.RealCheck.rectangular_sum
#print axioms PlanarLJ.RealCheck.rectangle_direct
#print axioms PlanarLJ.RealCheck.interior_direct
#print axioms PlanarLJ.RealCheck.disk_direct
#print axioms PlanarLJ.RealCheck.radius_direct
#print axioms PlanarLJ.RealCheck.selection_three
#print axioms PlanarLJ.RealCheck.make_poly
#print axioms PlanarLJ.RealCheck.poly_nonempty
#print axioms PlanarLJ.RealCheck.poly_dilate
#print axioms PlanarLJ.RealCheck.dilate_compact
#print axioms PlanarLJ.RealCheck.dilate_area
#print axioms PlanarLJ.RealCheck.dilate_radius
#print axioms PlanarLJ.RealCheck.dilate_proj
#print axioms PlanarLJ.RealCheck.frame_change
#print axioms PlanarLJ.RealCheck.same_frame
#print axioms PlanarLJ.RealCheck.absolute_unit
#print axioms PlanarLJ.RealCheck.near_tension
#print axioms PlanarLJ.RealCheck.patch_loss_estimate
#print axioms PlanarLJ.RealCheck.choose_patch

#print axioms PlanarLJ.Analysis.scalingChoice
#print axioms PlanarLJ.Analysis.countChoice
#print axioms PlanarLJ.Analysis.underfilledFrom18
#print axioms PlanarLJ.Analysis.equation21
#print axioms PlanarLJ.Analysis.oneAxisCompare
#print axioms PlanarLJ.Analysis.sliceHalfplane
#print axioms PlanarLJ.Analysis.vertical
#print axioms PlanarLJ.Analysis.horizontal
#print axioms PlanarLJ.Analysis.wulffConfined
#print axioms PlanarLJ.Analysis.gridEq
#print axioms PlanarLJ.Analysis.gridCompare
#print axioms PlanarLJ.Analysis.cauchyComplete
#print axioms PlanarLJ.Analysis.gridCauchy
#print axioms PlanarLJ.Analysis.areaExists
#print axioms PlanarLJ.Analysis.eventualLower
#print axioms PlanarLJ.Analysis.areaUnique
#print axioms PlanarLJ.Analysis.areaNonneg
#print axioms PlanarLJ.Analysis.innerBox
#print axioms PlanarLJ.Analysis.avgRight
#print axioms PlanarLJ.Analysis.areaLower
#print axioms PlanarLJ.Analysis.areaPositive
#print axioms PlanarLJ.Analysis.surfaceCorrect
#print axioms PlanarLJ.Model.potentialSquare
#print axioms PlanarLJ.Model.wellDepth
#print axioms PlanarLJ.Model.wellEquality
#print axioms PlanarLJ.Model.pairLower
#print axioms PlanarLJ.Model.embedSucc
#print axioms PlanarLJ.Model.energyRowRaw
#print axioms PlanarLJ.Model.energyRow
#print axioms PlanarLJ.Model.sumLower
#print axioms PlanarLJ.Model.twiceHalf
#print axioms PlanarLJ.Model.finiteLower
#print axioms PlanarLJ.Model.pairSymm
#print axioms PlanarLJ.Model.twoAtoms
#print axioms PlanarLJ.Model.twoAtomOptimum
#print axioms PlanarLJ.Model.latticeSquare
#print axioms PlanarLJ.Model.optimalAmongDilations
#print axioms PlanarLJ.Existence.indexAdmissible
#print axioms PlanarLJ.Existence.coordsIncreasing
#print axioms PlanarLJ.Existence.anyAdmissible
#print axioms PlanarLJ.Existence.asState
#print axioms PlanarLJ.Existence.coeffPos
#print axioms PlanarLJ.Existence.coeffPoly
#print axioms PlanarLJ.Existence.pairCoeff
#print axioms PlanarLJ.Existence.memberUpper
#print axioms PlanarLJ.Existence.coeffBound
#print axioms PlanarLJ.Existence.inPairs
#print axioms PlanarLJ.Existence.boundNearMin
#print axioms PlanarLJ.Existence.takeCluster
#print axioms PlanarLJ.Existence.distNear
#print axioms PlanarLJ.Existence.noCollision
#print axioms PlanarLJ.Existence.pairNear
#print axioms PlanarLJ.Existence.energyIndex
#print axioms PlanarLJ.Existence.costNear
#print axioms PlanarLJ.Existence.attained
#print axioms PlanarLJ.Existence.minimumSequence
#print axioms PlanarLJ.Analysis.flatOrigin
#print axioms PlanarLJ.Analysis.zpowerNonzero
#print axioms PlanarLJ.Analysis.firstLayer
#print axioms PlanarLJ.Analysis.weightSix
#print axioms PlanarLJ.Analysis.telescopeSix
#print axioms PlanarLJ.Analysis.partialSix
#print axioms PlanarLJ.Analysis.z6Ceiling
#print axioms PlanarLJ.Analysis.alphaTwo
#print axioms PlanarLJ.Analysis.latticeAttract
#print axioms PlanarLJ.Analysis.shiftedEnergy
#print axioms PlanarLJ.Analysis.shiftedNodup
#print axioms PlanarLJ.Analysis.appendEnergy
#print axioms PlanarLJ.Analysis.translateAway
#print axioms PlanarLJ.Analysis.negativeSum
#print axioms PlanarLJ.Analysis.zeroEnergy
#print axioms PlanarLJ.Analysis.subaddStrict
#print axioms PlanarLJ.Analysis.subadd
#print axioms PlanarLJ.Analysis.repeated
#print axioms PlanarLJ.Analysis.additionExcess
#print axioms PlanarLJ.Window.parity
#print axioms PlanarLJ.Window.intSmall
#print axioms PlanarLJ.Window.separated
#print axioms PlanarLJ.Window.boundedSites
#print axioms PlanarLJ.Window.blockCount
#print axioms PlanarLJ.Window.blocksCount
#print axioms PlanarLJ.Window.blocksSites
#print axioms PlanarLJ.Window.rowNodup
#print axioms PlanarLJ.Window.blockNodup
#print axioms PlanarLJ.Window.blocksNodup
#print axioms PlanarLJ.Window.geometricCounterexample
#print axioms PlanarLJ.Window.triangleSq
#print axioms PlanarLJ.Window.tubeAtEndpoint
#print axioms PlanarLJ.Window.strainCount
#print axioms PlanarLJ.Window.markedBound
#print axioms PlanarLJ.Window.correctedEstimate
#print axioms PlanarLJ.Window.correctedVanishes
#print axioms PlanarLJ.Analysis.budgetDom
#print axioms PlanarLJ.Analysis.coeffOpposite
#print axioms PlanarLJ.Analysis.farOpposite
#print axioms PlanarLJ.Analysis.firstCycleCap
#print axioms PlanarLJ.Analysis.cycleBudgetCap
#print axioms PlanarLJ.Analysis.totalBudget
#print axioms PlanarLJ.Model.geOne
#print axioms PlanarLJ.Model.axisLength
#print axioms PlanarLJ.Model.shellLength
#print axioms PlanarLJ.Model.embedEight
#print axioms PlanarLJ.Model.triMetric
#print axioms PlanarLJ.Model.triLower
#print axioms PlanarLJ.Model.shellLower
#print axioms PlanarLJ.Model.posCancel
#print axioms PlanarLJ.Model.divCancel
#print axioms PlanarLJ.Model.invPositive
#print axioms PlanarLJ.Model.cubeMono
#print axioms PlanarLJ.Model.denominatorLower
#print axioms PlanarLJ.Model.shellEstimate
#print axioms PlanarLJ.Model.appendSum
#print axioms PlanarLJ.Model.positiveSum
#print axioms PlanarLJ.Model.sumUpperScaled
#print axioms PlanarLJ.Model.telescopeStep
#print axioms PlanarLJ.Model.Zstep
#print axioms PlanarLJ.Model.Zzero
#print axioms PlanarLJ.Model.Zbounded
#print axioms PlanarLJ.Model.increasingLimit
#print axioms PlanarLJ.Model.Zconverges
#print axioms PlanarLJ.Model.bulkExists
#print axioms PlanarLJ.Analysis.sumFiltered
#print axioms PlanarLJ.Analysis.outsideLower
#print axioms PlanarLJ.Analysis.farLattice
#print axioms PlanarLJ.Analysis.outsideStep
#print axioms PlanarLJ.Analysis.cellStep
#print axioms PlanarLJ.Analysis.cellCard
#print axioms PlanarLJ.Analysis.cellLower
#print axioms PlanarLJ.Analysis.decreasingLimit
#print axioms PlanarLJ.Analysis.cellLimit
#print axioms PlanarLJ.Analysis.boundedLimit
#print axioms PlanarLJ.Analysis.finiteCell
#print axioms PlanarLJ.Analysis.eventuallyFinite
#print axioms PlanarLJ.Analysis.frozenMissingPairs
#print axioms PlanarLJ.Analysis.frozenPartialEstimate
#print axioms PlanarLJ.Analysis.cellInfEstimate
#print axioms PlanarLJ.Analysis.outgoingComparison
#print axioms PlanarLJ.Analysis.bothNormals
#print axioms PlanarLJ.Analysis.frozenComparisonProved
#print axioms PlanarLJ.Analysis.radiusFromCell
#print axioms PlanarLJ.Analysis.verifySeries
#print axioms PlanarLJ.Analysis.axisMap
#print axioms PlanarLJ.Analysis.natPower
#print axioms PlanarLJ.Analysis.mapNatSum
#print axioms PlanarLJ.Analysis.totEq
#print axioms PlanarLJ.Analysis.formMetric
#print axioms PlanarLJ.Analysis.boundOne
#print axioms PlanarLJ.Analysis.sumBracket
#print axioms PlanarLJ.Analysis.encloseBox
#print axioms PlanarLJ.Analysis.nrTen
#print axioms PlanarLJ.Analysis.nr106091
#print axioms PlanarLJ.Analysis.nr63757
#print axioms PlanarLJ.Analysis.nr100000
#print axioms PlanarLJ.Analysis.nr10000
#print axioms PlanarLJ.Analysis.ratioTransfer
#print axioms PlanarLJ.Analysis.ratioBox22
#print axioms PlanarLJ.Analysis.z6Transfer
#print axioms PlanarLJ.Analysis.z6Floor
#print axioms PlanarLJ.Analysis.floorTail
#print axioms PlanarLJ.Analysis.floorBoxes
#print axioms PlanarLJ.Analysis.alphaSharp
#print axioms PlanarLJ.Analysis.energyCeiling
#print axioms PlanarLJ.Analysis.dropLaw
#print axioms PlanarLJ.Analysis.dropBounds
#print axioms PlanarLJ.Analysis.scaledPairShift
#print axioms PlanarLJ.Analysis.farIncrement
#print axioms PlanarLJ.Analysis.nearIncrement
#print axioms PlanarLJ.Analysis.hitEdge
#print axioms PlanarLJ.Analysis.localFrame
#print axioms PlanarLJ.Analysis.gramDet
#print axioms PlanarLJ.Analysis.hitWindow
#print axioms PlanarLJ.Analysis.onePerSide
#print axioms PlanarLJ.Analysis.uniqueSum
#print axioms PlanarLJ.Analysis.countHits
#print axioms PlanarLJ.Analysis.penalNonneg
#print axioms PlanarLJ.Analysis.penalDown
#print axioms PlanarLJ.Analysis.reservePos
#print axioms PlanarLJ.Analysis.debitPos
#print axioms PlanarLJ.Analysis.debitAt
#print axioms PlanarLJ.Analysis.debitRow
#print axioms PlanarLJ.Compact.fixed
#print axioms PlanarLJ.Compact.refineNear
#print axioms PlanarLJ.Compact.upper
#print axioms PlanarLJ.Compact.lower
#print axioms PlanarLJ.Compact.eq_limit
#print axioms PlanarLJ.Compact.halfPos
#print axioms PlanarLJ.Compact.add
#print axioms PlanarLJ.Compact.sub
#print axioms PlanarLJ.Compact.absBounds
#print axioms PlanarLJ.Compact.mulSmall
#print axioms PlanarLJ.Compact.mul
#print axioms PlanarLJ.Compact.sum
#print axioms PlanarLJ.Compact.cluster
#print axioms PlanarLJ.Compact.finiteCluster
#print axioms PlanarLJ.Compact.minimalLimit
#print axioms PlanarLJ.Analysis.Dpos
#print axioms PlanarLJ.Analysis.blockedShort
#print axioms PlanarLJ.Analysis.debitCover
#print axioms PlanarLJ.Analysis.pointwiseBalance
#print axioms PlanarLJ.Analysis.diagRow
#print axioms PlanarLJ.Analysis.diagTotal
#print axioms PlanarLJ.Analysis.lossTotal
#print axioms PlanarLJ.Analysis.reducedDefectBound
#print axioms PlanarLJ.Analysis.separatedByComparison
#print axioms PlanarLJ.Box.clipAdd
#print axioms PlanarLJ.Box.sortedClip
#print axioms PlanarLJ.Box.clipExists
#print axioms PlanarLJ.Box.squareMono
#print axioms PlanarLJ.Box.coordSquare
#print axioms PlanarLJ.Box.alphaPositive
#print axioms PlanarLJ.Box.squarePos
#print axioms PlanarLJ.Box.cubePos
#print axioms PlanarLJ.Box.ratioPositive
#print axioms PlanarLJ.Box.clipLJ
#print axioms PlanarLJ.Box.sumCompare
#print axioms PlanarLJ.Box.sumMap
#print axioms PlanarLJ.Box.compress
#print axioms PlanarLJ.Analysis.packParameterBound
#print axioms PlanarLJ.Analysis.hardContact
#print axioms PlanarLJ.Analysis.angularLower
#print axioms PlanarLJ.Analysis.scoreDecreases
#print axioms PlanarLJ.Analysis.coeffRadial
#print axioms PlanarLJ.Analysis.packIdentity
#print axioms PlanarLJ.Analysis.sumScore
#print axioms PlanarLJ.Analysis.fixedContact
#print axioms PlanarLJ.Analysis.contactExclusion
#print axioms PlanarLJ.Analysis.separation82
#print axioms PlanarLJ.Analysis.smallTriangle
#print axioms PlanarLJ.Analysis.undoDistance
#print axioms PlanarLJ.Analysis.labeledSite
#print axioms PlanarLJ.Analysis.holeLabel
#print axioms PlanarLJ.Analysis.noHoles
#print axioms PlanarLJ.Analysis.innerHausdorff
#print axioms PlanarLJ.Analysis.spinSecond
#print axioms PlanarLJ.Analysis.boxAdd
#print axioms PlanarLJ.Analysis.boxTimes
#print axioms PlanarLJ.Analysis.boxSub
#print axioms PlanarLJ.Analysis.boxOrder
#print axioms PlanarLJ.Analysis.cycleLimit
#print axioms PlanarLJ.Analysis.detailedZIntervals
#print axioms PlanarLJ.Analysis.dilationDigits
#print axioms PlanarLJ.Analysis.nearLimitEquiv
#print axioms PlanarLJ.Analysis.nearPowers
#print axioms PlanarLJ.Analysis.nearStretch
#print axioms PlanarLJ.Analysis.nearSecant
#print axioms PlanarLJ.Analysis.dilationLimit
#print axioms PlanarLJ.Analysis.dilationLimitIff
#print axioms PlanarLJ.Analysis.appendixF7Cost
#print axioms PlanarLJ.Analysis.widthBounds
#print axioms PlanarLJ.Analysis.farTrialBudget
#print axioms PlanarLJ.Analysis.farTrial
#print axioms PlanarLJ.Analysis.trialTermBounds
#print axioms PlanarLJ.Analysis.trialDom
#print axioms PlanarLJ.Analysis.directTrialLimit
#print axioms PlanarLJ.Analysis.orbitCap
#print axioms PlanarLJ.Analysis.oppositeConstraints
#print axioms PlanarLJ.Analysis.sixfoldInradius
#print axioms PlanarLJ.Analysis.inradiusDisk
#print axioms PlanarLJ.Analysis.squareAlways
#print axioms PlanarLJ.Analysis.completeScaleSquare
#print axioms PlanarLJ.Analysis.energySquareIdentity
#print axioms PlanarLJ.Analysis.optimalScale
#print axioms PlanarLJ.Analysis.unscaledLower
#print axioms PlanarLJ.Analysis.quotientBound
#print axioms PlanarLJ.Analysis.maximizerFromGround
#print axioms PlanarLJ.Analysis.optimumAttained
#print axioms PlanarLJ.Analysis.g6aIdentity
#print axioms PlanarLJ.Analysis.g6aFinite
#print axioms PlanarLJ.Analysis.scaledKMargins
#print axioms PlanarLJ.Analysis.g6aLimitIff
#print axioms PlanarLJ.Analysis.moveBudget
#print axioms PlanarLJ.Analysis.improveOnce
#print axioms PlanarLJ.Analysis.permLen
#print axioms PlanarLJ.Analysis.editLength
#print axioms PlanarLJ.Analysis.editsBound
#print axioms PlanarLJ.Analysis.improvementAux
#print axioms PlanarLJ.Analysis.finiteImprovement
#print axioms PlanarLJ.Analysis.editBudget
#print axioms PlanarLJ.Analysis.groundEdits
#print axioms PlanarLJ.Analysis.boundedBoxes
#print axioms PlanarLJ.Analysis.radialSeries
#print axioms PlanarLJ.Analysis.directionalNonneg
#print axioms PlanarLJ.Analysis.spunMoment
#print axioms PlanarLJ.Analysis.equation20
#print axioms PlanarLJ.Exact.shortBonds
#print axioms PlanarLJ.Exact.goodFaceBounds
#print axioms PlanarLJ.Exact.distinctShells
#print axioms PlanarLJ.Exact.shellRounding
#print axioms PlanarLJ.Exact.radiusComparison
#print axioms PlanarLJ.Exact.sixfoldNumerics
#print axioms PlanarLJ.Exact.lastPackingComparison
#print axioms PlanarLJ.Exact.closestPairThresholds
#print axioms PlanarLJ.Exact.contractionArithmetic
#print axioms PlanarLJ.Exact.layerArithmetic
#print axioms PlanarLJ.Analysis.deepDist
#print axioms PlanarLJ.Analysis.errMajor
#print axioms PlanarLJ.Analysis.outsideErr
#print axioms PlanarLJ.Analysis.exteriorLinear
#print axioms PlanarLJ.Analysis.cellAccounting
#print axioms PlanarLJ.Analysis.cellPartialLower
#print axioms PlanarLJ.Analysis.linearLower
#print axioms PlanarLJ.Extraction.subseqCriterion
#print axioms PlanarLJ.Extraction.diagonal
#print axioms PlanarLJ.Analysis.spacedCount
#print axioms PlanarLJ.Analysis.detIntegral
#print axioms PlanarLJ.Analysis.integerJump
#print axioms PlanarLJ.Analysis.detJump
#print axioms PlanarLJ.Analysis.detGap
#print axioms PlanarLJ.Analysis.fibreCount
#print axioms PlanarLJ.Analysis.contactFloor
#print axioms PlanarLJ.Analysis.contactInequality
#print axioms PlanarLJ.Analysis.deletionOrForce
#print axioms PlanarLJ.Analysis.shortWitness
#print axioms PlanarLJ.Analysis.deleteSite
#print axioms PlanarLJ.Analysis.sharpOfSeparated
#print axioms PlanarLJ.Analysis.rightId
#print axioms PlanarLJ.Analysis.rightPos
#print axioms PlanarLJ.Analysis.nearPositive
#print axioms PlanarLJ.Analysis.nearRecip
#print axioms PlanarLJ.Analysis.evList
#print axioms PlanarLJ.Analysis.cancelEq
#print axioms PlanarLJ.Analysis.distMove
#print axioms PlanarLJ.Analysis.movingDist
#print axioms PlanarLJ.Analysis.divProd
#print axioms PlanarLJ.Analysis.ljSlope
#print axioms PlanarLJ.Analysis.diffAtZero
#print axioms PlanarLJ.Analysis.slopeNear
#print axioms PlanarLJ.Analysis.eventuallySeparate
#print axioms PlanarLJ.Analysis.rowSlope
#print axioms PlanarLJ.Analysis.directionalMin
#print axioms PlanarLJ.Analysis.forceBalance
#print axioms PlanarLJ.Analysis.crossingDerivative
#print axioms PlanarLJ.Analysis.crossingChain
#print axioms PlanarLJ.Analysis.rateForAllLoops
#print axioms PlanarLJ.Analysis.historyNonnegative
#print axioms PlanarLJ.Analysis.regularStep
#print axioms PlanarLJ.Analysis.historyBound
#print axioms PlanarLJ.Analysis.frontLimit
#print axioms PlanarLJ.Analysis.isoperimetryFromFront
#print axioms PlanarLJ.Analysis.axisMono
#print axioms PlanarLJ.Analysis.intAxis
#print axioms PlanarLJ.Analysis.latticeToBox
#print axioms PlanarLJ.Analysis.latticePlus
#print axioms PlanarLJ.Analysis.plusDist
#print axioms PlanarLJ.Analysis.plusInj
#print axioms PlanarLJ.Analysis.plusNodup
#print axioms PlanarLJ.Analysis.boxRadius
#print axioms PlanarLJ.Analysis.deepFull
#print axioms PlanarLJ.Analysis.nonposSubset
#print axioms PlanarLJ.Analysis.translatedRow
#print axioms PlanarLJ.Analysis.rowError
#print axioms PlanarLJ.Analysis.referenceLattice
#print axioms PlanarLJ.Analysis.outsideAttract
#print axioms PlanarLJ.Analysis.frozenRow
#print axioms PlanarLJ.Analysis.frozenUpper
#print axioms PlanarLJ.Analysis.linearUpper
#print axioms PlanarLJ.Analysis.indNonnegative
#print axioms PlanarLJ.Analysis.doubleUnique
#print axioms PlanarLJ.Analysis.claimCap
#print axioms PlanarLJ.Analysis.bySlot
#print axioms PlanarLJ.Analysis.oneVertex
#print axioms PlanarLJ.Analysis.rightTotal
#print axioms PlanarLJ.Analysis.reverseEdge
#print axioms PlanarLJ.Analysis.orientEdge
#print axioms PlanarLJ.Analysis.gabrielBound
#print axioms PlanarLJ.Analysis.viaKernel
#print axioms PlanarLJ.Analysis.finiteSharp
#print axioms PlanarLJ.Geometry.halfLineComparison
#print axioms PlanarLJ.Geometry.branchBound
#print axioms PlanarLJ.Geometry.noIndependentExtrema
#print axioms PlanarLJ.Geometry.rateBound
#print axioms PlanarLJ.Geometry.telescoping
#print axioms PlanarLJ.Geometry.oneTurn
#print axioms PlanarLJ.Geometry.exceptionalJump
#print axioms PlanarLJ.Geometry.sweptBudget
#print axioms PlanarLJ.Grid.addLast
#print axioms PlanarLJ.Grid.sumConst
#print axioms PlanarLJ.Grid.axisIdentity
#print axioms PlanarLJ.Grid.convIdentity
#print axioms PlanarLJ.Grid.squareIdentity
#print axioms PlanarLJ.Grid.sumSub
#print axioms PlanarLJ.Grid.blockPower
#print axioms PlanarLJ.Grid.natAdd
#print axioms PlanarLJ.Grid.natNonneg
#print axioms PlanarLJ.Grid.planeLocation
#print axioms PlanarLJ.Grid.difference
#print axioms PlanarLJ.Grid.reciprocalSquare
#print axioms PlanarLJ.Grid.locationPair
#print axioms PlanarLJ.Grid.sumFlat
#print axioms PlanarLJ.Grid.blockIndex
#print axioms PlanarLJ.Grid.blockEq
#print axioms PlanarLJ.Grid.bulkValue
#print axioms PlanarLJ.Grid.blockSurface
#print axioms PlanarLJ.Analysis.convexWulff
#print axioms PlanarLJ.Analysis.inverseSim
#print axioms PlanarLJ.Analysis.mapSegment
#print axioms PlanarLJ.Analysis.coreBody
#print axioms PlanarLJ.Analysis.distTwo
#print axioms PlanarLJ.Analysis.smallFraction
#print axioms PlanarLJ.Analysis.squareD2
#print axioms PlanarLJ.Analysis.fromScaledDistance
#print axioms PlanarLJ.Analysis.uniformSquares
#print axioms PlanarLJ.Analysis.shiftedAvg
#print axioms PlanarLJ.Analysis.squareCost
#print axioms PlanarLJ.Analysis.indMono
#print axioms PlanarLJ.Analysis.countCut
#print axioms PlanarLJ.Analysis.abscEq
#print axioms PlanarLJ.Analysis.cutAvg
#print axioms PlanarLJ.Analysis.avgScale
#print axioms PlanarLJ.Analysis.avgMono
#print axioms PlanarLJ.Analysis.avgZero
#print axioms PlanarLJ.Analysis.avgAdd
#print axioms PlanarLJ.Analysis.avgMul
#print axioms PlanarLJ.Analysis.intervalAvg
#print axioms PlanarLJ.Analysis.avgNonneg
#print axioms PlanarLJ.Analysis.intervalCompare
#print axioms PlanarLJ.Analysis.avgComm
#print axioms PlanarLJ.Analysis.quadEq
#print axioms PlanarLJ.Analysis.emptyMin
#print axioms PlanarLJ.Analysis.circlesPlane
#print axioms PlanarLJ.Analysis.commonVertex
#print axioms PlanarLJ.Analysis.leftNeq
#print axioms PlanarLJ.Analysis.sameTriple
#print axioms PlanarLJ.Analysis.pullLeft
#print axioms PlanarLJ.Analysis.labelUnique
#print axioms PlanarLJ.Analysis.normRot
#print axioms PlanarLJ.Analysis.normScale
#print axioms PlanarLJ.Analysis.unitSixth
#print axioms PlanarLJ.Analysis.labelAt
#print axioms PlanarLJ.Analysis.labelRegular
#print axioms PlanarLJ.Analysis.axisBound
#print axioms PlanarLJ.Analysis.axisNodup
#print axioms PlanarLJ.Analysis.latticeInj
#print axioms PlanarLJ.Analysis.cartesianNodup
#print axioms PlanarLJ.Analysis.splitRow
#print axioms PlanarLJ.Analysis.enumerateBox
#print axioms PlanarLJ.Analysis.latticeNodup
#print axioms PlanarLJ.Analysis.latticeSepBox
#print axioms PlanarLJ.Analysis.squareRadius
#print axioms PlanarLJ.Analysis.distZero
#print axioms PlanarLJ.Analysis.distSymm
#print axioms PlanarLJ.Analysis.boxGrows
#print axioms PlanarLJ.Analysis.cutoffDisk
#print axioms PlanarLJ.Analysis.frozenCell
#print axioms PlanarLJ.Analysis.referenceCell
#print axioms PlanarLJ.Analysis.limitOrder
#print axioms PlanarLJ.Analysis.axisInt
#print axioms PlanarLJ.Analysis.latticeOrigin
#print axioms PlanarLJ.Analysis.shellLattice
#print axioms PlanarLJ.Analysis.boxLattice
#print axioms PlanarLJ.Analysis.latticeDiff
#print axioms PlanarLJ.Analysis.latticeInt
#print axioms PlanarLJ.Analysis.latticeSep
#print axioms PlanarLJ.Analysis.latticeTerms
#print axioms PlanarLJ.Analysis.alphaOne
#print axioms PlanarLJ.Analysis.slopeBound
#print axioms PlanarLJ.Analysis.gainPerOrbit
#print axioms PlanarLJ.Analysis.intNegR
#print axioms PlanarLJ.Analysis.ringVectors
#print axioms PlanarLJ.Analysis.normThird
#print axioms PlanarLJ.Analysis.oppNorm
#print axioms PlanarLJ.Analysis.oppDot
#print axioms PlanarLJ.Analysis.sumRing
#print axioms PlanarLJ.Analysis.ringFloor
#print axioms PlanarLJ.Localization.sum_add
#print axioms PlanarLJ.Localization.sum_mul
#print axioms PlanarLJ.Localization.sum_zero
#print axioms PlanarLJ.Localization.sum_switch
#print axioms PlanarLJ.Localization.total_add
#print axioms PlanarLJ.Localization.total_mul
#print axioms PlanarLJ.Localization.polarization
#print axioms PlanarLJ.Localization.squareTest
#print axioms PlanarLJ.Localization.close_upper
#print axioms PlanarLJ.Localization.close_lower
#print axioms PlanarLJ.Localization.limit_nonneg
#print axioms PlanarLJ.Analysis.missingAtOne
#print axioms PlanarLJ.Analysis.missingRow
#print axioms PlanarLJ.Analysis.countMissing
#print axioms PlanarLJ.Analysis.finiteMomentSum
#print axioms PlanarLJ.Analysis.frozenWeightBounds
#print axioms PlanarLJ.Analysis.amgmMoment
#print axioms PlanarLJ.Analysis.nr106100
#print axioms PlanarLJ.Analysis.boundMoment
#print axioms PlanarLJ.Analysis.smallerMomentBox
#print axioms PlanarLJ.Analysis.fifthWeight
#print axioms PlanarLJ.Analysis.momentTailTerm
#print axioms PlanarLJ.Analysis.thirdTelescope
#print axioms PlanarLJ.Analysis.momentPartial
#print axioms PlanarLJ.Analysis.momentCap
#print axioms PlanarLJ.Analysis.packingParameterPos
#print axioms PlanarLJ.Analysis.eastUnit
#print axioms PlanarLJ.Analysis.farScore
#print axioms PlanarLJ.Analysis.natEleven
#print axioms PlanarLJ.Analysis.farBudget
#print axioms PlanarLJ.Analysis.normalizedPacking
#print axioms PlanarLJ.Analysis.packingFrom11
#print axioms PlanarLJ.Analysis.distinctSites
#print axioms PlanarLJ.Analysis.coordInject
#print axioms PlanarLJ.Analysis.nineUnique
#print axioms PlanarLJ.Analysis.nineShells
#print axioms PlanarLJ.Analysis.compareDiscs
#print axioms PlanarLJ.Analysis.noCross
#print axioms PlanarLJ.Analysis.weightedInterior
#print axioms PlanarLJ.Analysis.cannotSwap
#print axioms PlanarLJ.Analysis.anchorRules
#print axioms PlanarLJ.Analysis.frameMetric
#print axioms PlanarLJ.Analysis.anchorMetric
#print axioms PlanarLJ.Analysis.anchorInjective
#print axioms PlanarLJ.Analysis.anchorSeparated
#print axioms PlanarLJ.Analysis.anchorScore
#print axioms PlanarLJ.Analysis.actualDisplacement
#print axioms PlanarLJ.Analysis.appendixE2Series
#print axioms PlanarLJ.Analysis.projectedOrbit
#print axioms PlanarLJ.Analysis.orbitSquares
#print axioms PlanarLJ.Analysis.orbitLengths
#print axioms PlanarLJ.Analysis.absOfProjection
#print axioms PlanarLJ.Analysis.orbitAbs
#print axioms PlanarLJ.Analysis.lostLower
#print axioms PlanarLJ.Analysis.sixProjectionGain
#print axioms PlanarLJ.Analysis.cubeMajorant
#print axioms PlanarLJ.Analysis.firstShellMoments
#print axioms PlanarLJ.Analysis.axisConfined
#print axioms PlanarLJ.Analysis.gridViolations
#print axioms PlanarLJ.Analysis.outerAtGrid
#print axioms PlanarLJ.Analysis.commonGrid
#print axioms PlanarLJ.Analysis.outerArea
#print axioms PlanarLJ.Analysis.scaleProjection
#print axioms PlanarLJ.Analysis.outsideForcesCount
#print axioms PlanarLJ.Analysis.crystalZero
#print axioms PlanarLJ.Analysis.fullHausdorff
#print axioms PlanarLJ.Analysis.vsumPerm
#print axioms PlanarLJ.Analysis.vsumCongr
#print axioms PlanarLJ.Analysis.energyPerm
#print axioms PlanarLJ.Analysis.partition
#print axioms PlanarLJ.Analysis.sepPart
#print axioms PlanarLJ.Analysis.lengthPart
#print axioms PlanarLJ.Analysis.colSmall
#print axioms PlanarLJ.Analysis.oneCell
#print axioms PlanarLJ.Analysis.columnCount
#print axioms PlanarLJ.Analysis.countBox
#print axioms PlanarLJ.Analysis.coordBound
#print axioms PlanarLJ.Analysis.countDisk
#print axioms PlanarLJ.Model.synchronizedShape
#print axioms PlanarLJ.Model.synchronizedJoint
#print axioms PlanarLJ.Model.synchronizedFrom
#print axioms PlanarLJ.Model.targetOfMissingAnalysis
#print axioms PlanarLJ.Analysis.shiftParameters
#print axioms PlanarLJ.Analysis.reciprocalRemainder
#print axioms PlanarLJ.Analysis.pairRemainder
#print axioms PlanarLJ.Analysis.ratioGeometry
#print axioms PlanarLJ.Analysis.shiftDistance
#print axioms PlanarLJ.Analysis.relWeight
#print axioms PlanarLJ.Analysis.smallMovePair
#print axioms PlanarLJ.Analysis.coeffTotal
#print axioms PlanarLJ.Analysis.rowRemainder
#print axioms PlanarLJ.Grid.intVia
#print axioms PlanarLJ.Grid.intAdd
#print axioms PlanarLJ.Grid.intSub
#print axioms PlanarLJ.Grid.intMul
#print axioms PlanarLJ.Grid.intStrict
#print axioms PlanarLJ.Grid.intSmallLe
#print axioms PlanarLJ.Grid.intFour
#print axioms PlanarLJ.Grid.intThree
#print axioms PlanarLJ.Grid.planeMetric
#print axioms PlanarLJ.Grid.physicalSeparation
#print axioms PlanarLJ.Grid.validBlocks
#print axioms PlanarLJ.Grid.facingEdge
#print axioms PlanarLJ.Grid.locFacing
#print axioms PlanarLJ.Grid.horizontalSq
#print axioms PlanarLJ.Grid.tubeInPlane
#print axioms PlanarLJ.Grid.coversPhysical
#print axioms PlanarLJ.Grid.scalingBound
#print axioms PlanarLJ.Grid.surfaceOrderBlocks
#print axioms PlanarLJ.Grid.refuteAllEdges
#print axioms PlanarLJ.Grid.explicitRefutation
#print axioms PlanarLJ.Model.splitStrict
#print axioms PlanarLJ.Model.zeroExteriorControl
#print axioms PlanarLJ.Model.boundedFront
#print axioms PlanarLJ.Model.profileMargin
#print axioms PlanarLJ.Model.profiledSubsequence
#print axioms PlanarLJ.Model.concludeAbstractTarget
#print axioms PlanarLJ.Model.reduceAbstractTarget
#print axioms PlanarLJ.Analysis.forceAntisym
#print axioms PlanarLJ.Analysis.forceInternal
#print axioms PlanarLJ.Analysis.attractive
#print axioms PlanarLJ.Analysis.crossing
#print axioms PlanarLJ.Analysis.projectionGap
#print axioms PlanarLJ.Analysis.exposedStrip
#print axioms PlanarLJ.Analysis.intervalCount
#print axioms PlanarLJ.Analysis.projectedBound
#print axioms PlanarLJ.Analysis.boxTwo
#print axioms PlanarLJ.Analysis.ratioBoxTwo
#print axioms PlanarLJ.Analysis.ratioTail
#print axioms PlanarLJ.Analysis.ratioBoxes
#print axioms PlanarLJ.Analysis.alphaFloor
#print axioms PlanarLJ.Analysis.normNonnegative
#print axioms PlanarLJ.Analysis.turnNormal
#print axioms PlanarLJ.Analysis.thirdNormal
#print axioms PlanarLJ.Analysis.threeNormals
#print axioms PlanarLJ.Analysis.threeCutoffs
#print axioms PlanarLJ.Analysis.areaBaseLower
#print axioms PlanarLJ.Analysis.directionalCap
#print axioms PlanarLJ.Analysis.circumradius
#print axioms PlanarLJ.Analysis.rootCompare
#print axioms PlanarLJ.Analysis.fillCost
#print axioms PlanarLJ.Analysis.recoveryUpper
#print axioms PlanarLJ.Analysis.recoveryLimit
#print axioms PlanarLJ.Window.floorColumn
#print axioms PlanarLJ.Window.embedGeOne
#print axioms PlanarLJ.Window.rectangleCover
#print axioms PlanarLJ.Window.rootLower
#print axioms PlanarLJ.Window.notSmall
#print axioms PlanarLJ.Window.physicalLower
#print axioms PlanarLJ.Model.increaseComp
#print axioms PlanarLJ.Model.extractProfile
#print axioms PlanarLJ.Model.saturation
#print axioms PlanarLJ.Model.expandFrom
#print axioms PlanarLJ.Model.shapeFrom
#print axioms PlanarLJ.Model.jointFrom
#print axioms PlanarLJ.Model.reduceTarget
#print axioms PlanarLJ.Analysis.spinDet
#print axioms PlanarLJ.Analysis.rowCount
#print axioms PlanarLJ.Analysis.detSpan
#print axioms PlanarLJ.Analysis.startCount
#print axioms PlanarLJ.Analysis.scaleInject
#print axioms PlanarLJ.Analysis.scaleAdmissible
#print axioms PlanarLJ.Analysis.sumStrictWitness
#print axioms PlanarLJ.Analysis.powerNonneg
#print axioms PlanarLJ.Analysis.momentPositive
#print axioms PlanarLJ.Analysis.scalePairFormula
#print axioms PlanarLJ.Analysis.scaleEnergyFormula
#print axioms PlanarLJ.Analysis.positiveRatio
#print axioms PlanarLJ.Analysis.cubeStepBound
#print axioms PlanarLJ.Analysis.smallStep
#print axioms PlanarLJ.Analysis.positiveCubeRoot
#print axioms PlanarLJ.Analysis.positiveSixthRoot
#print axioms PlanarLJ.Analysis.weightNonneg
#print axioms PlanarLJ.Analysis.squareMomentNonneg
#print axioms PlanarLJ.Analysis.shellMoment
#print axioms PlanarLJ.Analysis.squareMomentBound
#print axioms PlanarLJ.Analysis.rowTailVanish
#print axioms PlanarLJ.Analysis.firstDirection
#print axioms PlanarLJ.Analysis.firstWeighted
#print axioms PlanarLJ.Analysis.appendixE4b
#print axioms PlanarLJ.Analysis.trialSaving
#print axioms PlanarLJ.Analysis.trialLower
#print axioms PlanarLJ.Analysis.finalE7Arithmetic
#print axioms PlanarLJ.Selection.radius
#print axioms PlanarLJ.Selection.margin
#print axioms PlanarLJ.Selection.select
#print axioms PlanarLJ.Selection.strictSplit
#print axioms PlanarLJ.Selection.noSplit
#print axioms PlanarLJ.Selection.stability
#print axioms PlanarLJ.Selection.vertexCover
#print axioms PlanarLJ.Analysis.minMember
#print axioms PlanarLJ.Analysis.memPairs
#print axioms PlanarLJ.Analysis.closest
#print axioms PlanarLJ.Analysis.closestWeight
#print axioms PlanarLJ.Analysis.nearExclusion
#print axioms PlanarLJ.Analysis.improvedGroundSep
#print axioms PlanarLJ.Analysis.uniformRow
#print axioms PlanarLJ.Analysis.minLinear
#print axioms PlanarLJ.Analysis.stability
#print axioms PlanarLJ.Analysis.oneStep
#print axioms PlanarLJ.Analysis.grows
#print axioms PlanarLJ.Analysis.along
#print axioms PlanarLJ.Analysis.chooseLater
#print axioms PlanarLJ.Analysis.boundedSubsequence
#print axioms PlanarLJ.Analysis.scaledBound
#print axioms PlanarLJ.Analysis.energyExtraction
#print axioms PlanarLJ.Analysis.energyLimitIff
#print axioms PlanarLJ.Analysis.latticeSumExists
#print axioms PlanarLJ.Analysis.positiveSubset
#print axioms PlanarLJ.Analysis.spunZ
#print axioms PlanarLJ.Analysis.rotateDomination
#print axioms PlanarLJ.Analysis.spunSumLimit
#print axioms PlanarLJ.Analysis.exactBoxes
#print axioms PlanarLJ.Analysis.nr22
#print axioms PlanarLJ.Analysis.tightPoint
#print axioms PlanarLJ.Analysis.fourthPos
#print axioms PlanarLJ.Analysis.fourthTelescope
#print axioms PlanarLJ.Analysis.tightPartial
#print axioms PlanarLJ.Analysis.tightTail
#print axioms PlanarLJ.Analysis.nr1061
#print axioms PlanarLJ.Analysis.ratioMargins
#print axioms PlanarLJ.Analysis.strictRatio
#print axioms PlanarLJ.Analysis.annulusPoint
#print axioms PlanarLJ.Analysis.nr2
#print axioms PlanarLJ.Analysis.nr3
#print axioms PlanarLJ.Analysis.annulus
#print axioms PlanarLJ.Analysis.tailAux
#print axioms PlanarLJ.Analysis.tailEstimate
#print axioms PlanarLJ.Analysis.rowTail
#print axioms PlanarLJ.Analysis.rowBound
#print axioms PlanarLJ.Analysis.permSite
#print axioms PlanarLJ.Analysis.siteNonpos
#print axioms PlanarLJ.Analysis.spunCostLe
#print axioms PlanarLJ.Analysis.spunInfLe
#print axioms PlanarLJ.Analysis.spunTensionLe
#print axioms PlanarLJ.Analysis.sixfoldEquality
#print axioms PlanarLJ.Analysis.tensionSymmetry
#print axioms PlanarLJ.Analysis.spinBody
#print axioms PlanarLJ.Analysis.tensionPositive
#print axioms PlanarLJ.Analysis.interiorFromRectangles
#print axioms PlanarLJ.Analysis.spinDot
#print axioms PlanarLJ.Analysis.spinCross
#print axioms PlanarLJ.Analysis.spinUnit
#print axioms PlanarLJ.Analysis.spinD2
#print axioms PlanarLJ.Analysis.spinThree
#print axioms PlanarLJ.Analysis.spinOnto
#print axioms PlanarLJ.Analysis.spinInj
#print axioms PlanarLJ.Analysis.spinMem
#print axioms PlanarLJ.Analysis.spinNodup
#print axioms PlanarLJ.Analysis.spinLattice
#print axioms PlanarLJ.Analysis.spinLatticeIff
#print axioms PlanarLJ.Analysis.spinSquare
#print axioms PlanarLJ.Analysis.spinAdmissible
#print axioms PlanarLJ.Analysis.spinPair
#print axioms PlanarLJ.Analysis.negativeExtras
#print axioms PlanarLJ.Analysis.finiteCutoff
#print axioms PlanarLJ.Analysis.spunWithin
#print axioms PlanarLJ.Analysis.extraDistant
#print axioms PlanarLJ.Analysis.spunOuterLe
#print axioms PlanarLJ.Analysis.spunPartialLe
#print axioms PlanarLJ.Analysis.positiveSplit
#print axioms PlanarLJ.Analysis.firstOrLarger
#print axioms PlanarLJ.Analysis.unitSlope
#print axioms PlanarLJ.Analysis.posSqBounds
#print axioms PlanarLJ.Analysis.normOrigin
#print axioms PlanarLJ.Analysis.dotOrigin
#print axioms PlanarLJ.Analysis.unitZ
#print axioms PlanarLJ.Analysis.stressDom
#print axioms PlanarLJ.Analysis.slopePressure
#print axioms PlanarLJ.Analysis.stressIdentity
#print axioms PlanarLJ.Analysis.boxEqLimit
#print axioms PlanarLJ.Analysis.boxReplace
#print axioms PlanarLJ.Analysis.normalStressZero
#print axioms PlanarLJ.Analysis.layerLinearTerm
#print axioms PlanarLJ.Analysis.frame
#print axioms PlanarLJ.Analysis.reverseFrame
#print axioms PlanarLJ.Analysis.projections
#print axioms PlanarLJ.Analysis.rotatedCell
#print axioms PlanarLJ.Analysis.capOr
#print axioms PlanarLJ.Analysis.stripCap
#print axioms PlanarLJ.Analysis.layerCount
#print axioms PlanarLJ.Analysis.nearNat
#print axioms PlanarLJ.Analysis.nr72
#print axioms PlanarLJ.Analysis.sumLayers
#print axioms PlanarLJ.Analysis.boundarySum
#print axioms PlanarLJ.Analysis.cellSep
#print axioms PlanarLJ.Analysis.contractNear
#print axioms PlanarLJ.Analysis.dotSim
#print axioms PlanarLJ.Analysis.crystalBuffer
#print axioms PlanarLJ.Analysis.supportDistance
#print axioms PlanarLJ.Analysis.slopeLimits
#print axioms PlanarLJ.Analysis.layerBounds
#print axioms PlanarLJ.Analysis.layerLimit
#print axioms PlanarLJ.Analysis.layerEventually
#print axioms PlanarLJ.Analysis.appendixE4a
#print axioms PlanarLJ.Analysis.finiteCeil
#print axioms PlanarLJ.Analysis.genericExists
#print axioms PlanarLJ.Analysis.rayEnd
#print axioms PlanarLJ.Analysis.rayFirst
#print axioms PlanarLJ.Analysis.rayLast
#print axioms PlanarLJ.Analysis.followsRay
#print axioms PlanarLJ.Analysis.rayRelation
#print axioms PlanarLJ.Analysis.onRayFormula
#print axioms PlanarLJ.Analysis.rayPlane
#print axioms PlanarLJ.Analysis.diskNonnegative
#print axioms PlanarLJ.Analysis.diameterInterp
#print axioms PlanarLJ.Analysis.noMidSite
#print axioms PlanarLJ.Analysis.slopeUnique
#print axioms PlanarLJ.Grid.fourthLower
#print axioms PlanarLJ.Grid.strongShell
#print axioms PlanarLJ.Grid.errPos
#print axioms PlanarLJ.Grid.errStep
#print axioms PlanarLJ.Grid.errTotal
#print axioms PlanarLJ.Grid.errBound
#print axioms PlanarLJ.Grid.Zinterval
#print axioms PlanarLJ.Grid.rectEq
#print axioms PlanarLJ.Grid.termNonneg
#print axioms PlanarLJ.Grid.axisMono
#print axioms PlanarLJ.Grid.rectMono
#print axioms PlanarLJ.Grid.rectInterval
#print axioms PlanarLJ.Analysis.commonTail
#print axioms PlanarLJ.Analysis.liminfExists
#print axioms PlanarLJ.Analysis.tensionExists
#print axioms PlanarLJ.Analysis.infUnique
#print axioms PlanarLJ.Analysis.liminfLe
#print axioms PlanarLJ.Analysis.tensionUnique
#print axioms PlanarLJ.Analysis.cellLawExists
#print axioms PlanarLJ.Analysis.wulffBounded
#print axioms PlanarLJ.Analysis.infExists
#print axioms PlanarLJ.Analysis.infLower
#print axioms PlanarLJ.Analysis.natPos
#print axioms PlanarLJ.Analysis.lowerEquiv
#print axioms PlanarLJ.Analysis.ratioInf
#print axioms PlanarLJ.Analysis.largeNat
#print axioms PlanarLJ.Analysis.finiteBlockComparison
#print axioms PlanarLJ.Analysis.thermodynamicLimit
#print axioms PlanarLJ.Analysis.rootSquare
#print axioms PlanarLJ.Analysis.upperBulk
#print axioms PlanarLJ.Analysis.finiteSharpIff
#print axioms PlanarLJ.Analysis.bulkIff
#print axioms PlanarLJ.Analysis.rootPos
#print axioms PlanarLJ.Analysis.rootLarge
#print axioms PlanarLJ.Analysis.collapse
#print axioms PlanarLJ.Analysis.surfaceTestIff
#print axioms PlanarLJ.Analysis.thermodynamicResult
#print axioms PlanarLJ.Analysis.pressureFactor
#print axioms PlanarLJ.Analysis.shiftedFarPair
#print axioms PlanarLJ.Analysis.trialValue
#print axioms PlanarLJ.Analysis.trialPos
#print axioms PlanarLJ.Analysis.firstErrorBounds
#print axioms PlanarLJ.Analysis.firstErrorMajorant
#print axioms PlanarLJ.Analysis.shiftedNearPair
#print axioms PlanarLJ.Analysis.turnCyc
#print axioms PlanarLJ.Analysis.turnFlip
#print axioms PlanarLJ.Analysis.planeAverage
#print axioms PlanarLJ.Analysis.solveCenter
#print axioms PlanarLJ.Analysis.sideFormula
#print axioms PlanarLJ.Analysis.diameterFree
#print axioms PlanarLJ.Analysis.sidePlane
#print axioms PlanarLJ.Analysis.directSide
#print axioms PlanarLJ.Analysis.leftCyc
#print axioms PlanarLJ.Analysis.goodCyc
#print axioms PlanarLJ.Analysis.insidePositive
#print axioms PlanarLJ.Analysis.noInterior
#print axioms PlanarLJ.Analysis.strictDisk
#print axioms PlanarLJ.Analysis.goodEmptyDisk
#print axioms PlanarLJ.Grid.natMul
#print axioms PlanarLJ.Grid.natGe
#print axioms PlanarLJ.Grid.blockLoc
#print axioms PlanarLJ.Grid.crossDistance
#print axioms PlanarLJ.Grid.crossLJ
#print axioms PlanarLJ.Grid.scaledDouble
#print axioms PlanarLJ.Grid.crossBound
#print axioms PlanarLJ.Grid.combinedEnergy
#print axioms PlanarLJ.Grid.natCount
#print axioms PlanarLJ.Grid.twoBlockSurface
#print axioms PlanarLJ.Analysis.twoDimShift
#print axioms PlanarLJ.Analysis.ljOuterSign
#print axioms PlanarLJ.Analysis.ljContact
#print axioms PlanarLJ.Analysis.crossBoundMember
#print axioms PlanarLJ.Analysis.alignedCoupling
#print axioms PlanarLJ.Analysis.nonemptySites
#print axioms PlanarLJ.Analysis.bindAtContact
#print axioms PlanarLJ.Analysis.unitBinding
#print axioms PlanarLJ.Analysis.minimumOne
#print axioms PlanarLJ.Analysis.deletionAverage
#print axioms PlanarLJ.Analysis.separationEnergy
#print axioms PlanarLJ.Grid.floorRoot
#print axioms PlanarLJ.Grid.natOrder
#print axioms PlanarLJ.Grid.boundedFirst
#print axioms PlanarLJ.Grid.distantPair
#print axioms PlanarLJ.Grid.distant
#print axioms PlanarLJ.Grid.addOne
#print axioms PlanarLJ.Grid.freeMono
#print axioms PlanarLJ.Grid.blockValid
#print axioms PlanarLJ.Grid.negativeBulk
#print axioms PlanarLJ.Grid.positiveUpper
#print axioms PlanarLJ.Grid.surfaceUpper
#print axioms PlanarLJ.Grid.finiteAndSurface
#print axioms PlanarLJ.Analysis.atUnitScale
#print axioms PlanarLJ.Analysis.finiteVirial
#print axioms PlanarLJ.Analysis.groundDilation
#print axioms PlanarLJ.Analysis.sixthChord
#print axioms PlanarLJ.Analysis.stretchPos
#print axioms PlanarLJ.Analysis.scaledSecant
#print axioms PlanarLJ.Analysis.stretchCost
#print axioms PlanarLJ.Analysis.slopeRay
#print axioms PlanarLJ.Analysis.slopeRayLe
#print axioms PlanarLJ.Analysis.minSite
#print axioms PlanarLJ.Analysis.findCharge
#print axioms PlanarLJ.Analysis.slotOverlap
#print axioms PlanarLJ.Analysis.distinctStarts
#print axioms PlanarLJ.Analysis.claimUnique
#print axioms PlanarLJ.Analysis.topUnique
#print axioms PlanarLJ.Window.psq
#print axioms PlanarLJ.Window.psq_pos
#print axioms PlanarLJ.Window.injectiveSites
#print axioms PlanarLJ.Window.squareDistance
#print axioms PlanarLJ.Window.onlyEndpoints
#print axioms PlanarLJ.Window.allEmpty
#print axioms PlanarLJ.Window.exceedsLongThreshold
#print axioms PlanarLJ.Window.stripsNotNegligible
#print axioms PlanarLJ.Window.vertexUpperVanishes
