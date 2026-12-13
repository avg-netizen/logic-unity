"""Regression checks for import forms present in the I1 dependency closure."""
import unittest

from check_formalization import lean_imports


class Imports(unittest.TestCase):
    def test_repeated_command_on_one_line(self):
        self.assertEqual(lean_imports("import LogicUnity.A import LogicUnity.B"),
                         ["LogicUnity.A", "LogicUnity.B"])

    def test_multiple_modules_and_visibility(self):
        self.assertEqual(lean_imports("public import LogicUnity.A LogicUnity.B\n"
                                      "private import Mathlib.Logic.Relation\n"),
                         ["LogicUnity.A", "LogicUnity.B", "Mathlib.Logic.Relation"])

    def test_nested_comments_do_not_add_dependencies(self):
        self.assertEqual(lean_imports("/- import False.A /- import False.B -/ -/\n"
                                      "import LogicUnity.A -- import False.C\n"),
                         ["LogicUnity.A"])

    def test_strings_do_not_add_dependencies(self):
        self.assertEqual(lean_imports('def s := "import False.A"\n'
                                      'import LogicUnity.A\n'), ["LogicUnity.A"])

    def test_bad_token_is_rejected(self):
        with self.assertRaises(RuntimeError):
            lean_imports("import LogicUnity.A; malformed")


if __name__ == "__main__":
    unittest.main()
