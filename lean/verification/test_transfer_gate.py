"""Check that the extra Lineages scope is opt-in and the transfer roots are pinned."""
import unittest

import check_formalization as gate


class TransferGateTests(unittest.TestCase):
    def test_scope(self):
        roots = gate.transfer_targets()
        self.assertEqual(len(roots), len(set(roots)))
        self.assertTrue({
            "LogicUnity.CrossRepo.FiniteCeiling",
            "LogicUnity.CrossRepo.FiniteMove",
            "LogicUnity.CrossRepo.FiniteReply",
            "LogicUnity.CrossRepo.FiniteObstruction",
            "LogicUnity.CrossRepo.FiniteDiagonal",
            "LogicUnity.CrossRepo.LevelBarrier",
            "LogicUnity.CrossRepo.LevelLadder",
            "LogicUnity.Lanes.AstraC4.FinitePairFullPaletteQPNRXPrebucketedCertificate",
            "LogicUnity.Lanes.AstraC4.QPNRegularClosed",
            "LogicUnity.Lanes.AstraC4.QPNTZero",
            "LogicUnity.CrossRepo.TowerBase",
            "LogicUnity.CrossRepo.TowerShift",
            "LogicUnity.CrossRepo.TowerEval",
            "LogicUnity.CrossRepo.TowerCover",
            "LogicUnity.CrossRepo.TowerRange",
            "LogicUnity.CrossRepo.TowerPrefix",
            "LogicUnity.CrossRepo.ZetaBand",
            "LogicUnity.CrossRepo.LiftSupport",
            "LogicUnity.CrossRepo.GapCap",
            "LogicUnity.CrossRepo.GapShift",
            "LogicUnity.CrossRepo.GapLimit",
            "LogicUnity.CrossRepo.MovingPrefix",
            "LogicUnity.CrossRepo.MovingStep",
            "LogicUnity.CrossRepo.MovingAppend",
            "LogicUnity.CrossRepo.GapAppend",
            "LogicUnity.CrossRepo.ZetaExposure",
            "LogicUnity.CrossRepo.PrefixCriterion",
            "LogicUnity.CrossRepo.ZetaExtension",
            "LogicUnity.CrossRepo.FiniteLevelExtension",
            "LogicUnity.Lanes.AstraC4.NPQScale",
            "LogicUnity.Lanes.AstraC4.QPNScale",
            "LogicUnity.CrossRepo.ShortArithmetic",
            "LogicUnity.CrossRepo.ShortStep",
            "LogicUnity.CrossRepo.ShortList",
            "LogicUnity.CrossRepo.ShortTransport",
            "LogicUnity.CrossRepo.ShortCaps",
            "LogicUnity.CrossRepo.LongExtension",
            "LogicUnity.Lanes.AstraC4.QPNLine",
            "LogicUnity.Lanes.AstraC4.NPQLine",
            "LogicUnity.Lanes.AstraC4.QPNTZeroLine",
            "LogicUnity.CrossRepo.RaiseAnchor",
            "LogicUnity.CrossRepo.MatrixMove",
            "LogicUnity.CrossRepo.AtomSubstitution",
            "LogicUnity.CrossRepo.LimitExtension",
            "LogicUnity.CrossRepo.PrincipalExtension",
            "LogicUnity.CrossRepo.LongPartner",
            "LogicUnity.CrossRepo.HowardThreshold",
            "LogicUnity.Lanes.AstraC4.RadixLine",
            "LogicUnity.Lanes.AstraC4.NPQEnd",
            "LogicUnity.Lanes.AstraC4.QPNEnd",
            "LogicUnity.Lanes.AstraC4.EndPairLine",
            "LogicUnity.CrossRepo.AnchorCaps",
            "LogicUnity.CrossRepo.FirstTarget",
            "LogicUnity.CrossRepo.CompressAtLimit",
            "LogicUnity.CrossRepo.BoundedImage",
            "LogicUnity.CrossRepo.OrdinarySpectrum",
            "LogicUnity.CrossRepo.StackTerminal",
            "LogicUnity.CrossRepo.TerminalPaths",
            "LogicUnity.CrossRepo.GlobalCaps",
            "LogicUnity.CrossRepo.GlobalMove",
            "LogicUnity.CrossRepo.GlobalImage",
            "LogicUnity.CrossRepo.OneRowCore",
            "LogicUnity.CrossRepo.WitnessHeight",
            "LogicUnity.CrossRepo.StackOperation",
            "LogicUnity.CrossRepo.StackCore",
            "LogicUnity.Lanes.AstraC4.QPNRegular",
            "LogicUnity.Lanes.AstraC4.TZeroClosure",
            "LogicUnity.CrossRepo.TerminalTranslation",
            "LogicUnity.CrossRepo.DepthOperation",
            "LogicUnity.CrossRepo.DepthCore",
            "LogicUnity.CrossRepo.MixedTranslation",
            "LogicUnity.CrossRepo.CrossingPlacement",
            "LogicUnity.CrossRepo.CapCeiling",
            "LogicUnity.CrossRepo.CapClosure",
            "LogicUnity.CrossRepo.LevelCore",
            "LogicUnity.CrossRepo.FirstAdditivePair",
            "LogicUnity.CrossRepo.PowerTargets",
            "LogicUnity.CrossRepo.MixedOperation",
            "LogicUnity.CrossRepo.MixedCore",
            "LogicUnity.CrossRepo.IntersectionScale",
            "LogicUnity.CrossRepo.UniqueCrossing",
            "LogicUnity.CrossRepo.SignedCoreTransfer",
            "LogicUnity.CrossRepo.NestedCore",
            "LogicUnity.CrossRepo.NestedOperation",
            "LogicUnity.CrossRepo.HigherBracketClosure",
            "LogicUnity.CrossRepo.TripleOmegaSuccessorLowerBand",
            "LogicUnity.Lanes.AstraA6.PacketReturnInvariant",
            "LogicUnity.Lanes.AstraC4.ResidualStructure",
        }.issubset(roots))
        for module in roots:
            self.assertTrue(gate.local_source(module).is_file(), module)

    def test_import_boundary(self):
        self.assertIn("Proofs.N61.CoreExtraction", gate.overlay_modules())
        with self.assertRaisesRegex(RuntimeError, "Unconfigured external import"):
            gate.import_plan(["Proofs.N61.CoreExtraction"])
        with self.assertRaisesRegex(RuntimeError, "Unconfigured external import"):
            gate.import_plan(["Proofs.N61.Unpinned"], transfer=True)
